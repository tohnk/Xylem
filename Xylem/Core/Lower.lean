import Xylem.Core.TypeCheck
import Xylem.Core.CoreIr

namespace Xylem.Core

/-!
Whole-program monomorphization, closure conversion, nested pattern compilation,
nested record-update desugaring, `deriving (Eq, Ord)` synthesis, and ANF lowering
(`TModule → CoreProgram`).
- Rejects polymorphic recursion explicitly at compile time.
- Auto-unboxes non-recursive single-constructor single-field ADTs (`.unboxedWrapper`).
- Pure and total (zero `partial`).
-/

structure LowerError where
  span : Span
  message : String
  deriving Repr, BEq

private def mangleTy : Ty -> String :=
  let rec go (fuel : Nat) (t : Ty) : String :=
    match fuel with
    | 0 => "X"
    | fuel' + 1 =>
      match t with
      | .int => "Int"
      | .byte => "Byte"
      | .float => "Float"
      | .bool => "Bool"
      | .char => "Char"
      | .unit => "Unit"
      | .tuple es => "Tup" ++ toString es.length ++ "_" ++ String.intercalate "_" (es.map (go fuel')) ++ "_E"
      | .adt n => n
      | .record n => n
      | .fn ps r => "Fn" ++ toString ps.length ++ "_" ++ String.intercalate "_" (ps.map (go fuel')) ++ "_R_" ++ go fuel' r ++ "_E"
  go 48

private def mangleInst (base : String) (args : List Ty) : String :=
  if args.isEmpty then base
  else base ++ "__" ++ String.intercalate "__" (args.map mangleTy)

private abbrev RenameEnv := List (String × String × Ty)

private def lookupRename (name : String) : RenameEnv -> Option (String × Ty)
  | [] => none
  | (orig, unique, ty) :: rest =>
    if orig == name then some (unique, ty) else lookupRename name rest

private structure MonoState where
  nextTemp : Nat
  nextClosure : Nat
  adts : List MonoAdt
  records : List MonoRecord
  functions : List CoreFn
  closures : List CoreClosureFn
  doneFns : List String -- mangled names already specialized or in-progress
  activeFns : List (String × List Ty) -- `(origFnName, concreteTyArgs)` for poly-recursion check
  doneTypes : List String -- mangled ADT/record names already registered
  activeTypes : List String -- cycle detection for recursive ADT representation check
  doneEqs : List String -- mangled `__eq_*` helpers
  doneCmps : List String -- mangled `__cmp_*` helpers

private def freshName (pfx : String) (st : MonoState) : String × MonoState :=
  (s!"{pfx}_{st.nextTemp}", { st with nextTemp := st.nextTemp + 1 })

private def freshClosureName (st : MonoState) : String × MonoState :=
  (s!"clo_{st.nextClosure}", { st with nextClosure := st.nextClosure + 1 })

private def findAdtInfo (tm : TModule) (name : String) : Option AdtInfo :=
  tm.adts.find? (fun a => a.name == name)

private def findRecordInfo (tm : TModule) (name : String) : Option RecordInfo :=
  tm.records.find? (fun r => r.name == name)

private def findTFn (tm : TModule) (name : String) : Option TFn :=
  tm.functions.find? (fun f => f.name == name)

private def findMonoAdt (st : MonoState) (monoName : String) : Option MonoAdt :=
  st.adts.find? (fun a => a.monoName == monoName)

private def findMonoRecord (st : MonoState) (monoName : String) : Option MonoRecord :=
  st.records.find? (fun r => r.monoName == monoName)

/-- Check whether `targetMonoName` occurs inside a `Ty` (used to prevent unboxing recursive 1-field ADTs). -/
private def tyMentionsAdt (target : String) : Ty -> Bool :=
  let rec go (fuel : Nat) (t : Ty) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match t with
      | .adt n => n == target
      | .tuple es => es.any (go fuel')
      | .fn ps r => ps.any (go fuel') || go fuel' r
      | .int | .byte | .float | .bool | .char | .unit | .record _ => false
  go 48

/-- Check whether a concrete `Ty` satisfies `Eq` under `tm`. -/
private def checkConcreteEq (tm : TModule) (sp : Span) (t : Ty) (st : MonoState) :
    Except LowerError Unit := do
  let rec go (fuel : Nat) (ty : Ty) : Except LowerError Unit := do
    match fuel with
    | 0 => return ()
    | fuel' + 1 =>
      match ty with
      | .int | .byte | .float | .bool | .char | .unit => return ()
      | .fn _ _ =>
        throw { span := sp, message := "cannot compare function values with `==` or `!=` (does not satisfy `Eq`)" }
      | .tuple es =>
        for e in es do go fuel' e
      | .adt monoName =>
        let baseName := (monoName.splitOn "__").headD monoName
        match findAdtInfo tm baseName with
        | some adt =>
          if !adt.hasEq then
            throw { span := sp, message := s!"type `{adt.name}` does not derive `Eq`" }
        | none => pure ()
        if let some madt := findMonoAdt st monoName then
          for c in madt.ctors do
            for fty in c.fields do
              if fty != ty then go fuel' fty
      | .record monoName =>
        let baseName := (monoName.splitOn "__").headD monoName
        match findRecordInfo tm baseName with
        | some r =>
          if !r.hasEq then
            throw { span := sp, message := s!"record `{r.name}` does not derive `Eq`" }
        | none => pure ()
        if let some mrec := findMonoRecord st monoName then
          for (_, fty) in mrec.fields do
            if fty != ty then go fuel' fty
  go 32 t

/-- Resolve an `InferTy` under the module's HM substitution (when `useSubst = true`) +
    current specialization `tyMap`, registering any referenced monomorphized ADTs & records.
    When resolving canonical `AdtInfo`/`RecordInfo` field definitions, pass `useSubst = false`
    so canonical type-parameter IDs (`0, 1, ...`) are never shadowed by unification variables in `tm.subst`. -/
private def resolveConcreteTy (fuel : Nat) (tm : TModule) (tyMap : List (Nat × Ty))
    (sp : Span) (t : InferTy) (st : MonoState) (useSubst : Bool := true) :
    Except LowerError (Ty × MonoState) := do
  match fuel with
  | 0 => throw { span := sp, message := "type monomorphization depth limit exceeded" }
  | fuel' + 1 =>
    let resolved := if useSubst then applySubst tm.subst t else t
    match resolved with
    | .int => return (.int, st)
    | .byte => return (.byte, st)
    | .float => return (.float, st)
    | .bool => return (.bool, st)
    | .char => return (.char, st)
    | .unit => return (.unit, st)
    | .tVar id =>
      match tyMap.find? (fun (k, _) => k == id) with
      | some (_, ct) => return (ct, st)
      | none =>
        throw { span := sp, message := s!"ambiguous unresolved type variable `?t{id}` during monomorphization (add a type annotation)" }
    | .tuple es =>
      let mut curSt := st
      let mut ces : List Ty := []
      for e in es do
        let (ce, s') <- resolveConcreteTy fuel' tm tyMap sp e curSt useSubst
        ces := ces ++ [ce]
        curSt := s'
      return (.tuple ces, curSt)
    | .fn ps r =>
      let mut curSt := st
      let mut cps : List Ty := []
      for p in ps do
        let (cp, s') <- resolveConcreteTy fuel' tm tyMap sp p curSt useSubst
        cps := cps ++ [cp]
        curSt := s'
      let (cr, s') <- resolveConcreteTy fuel' tm tyMap sp r curSt useSubst
      return (.fn cps cr, s')
    | .con name args =>
      let mut curSt := st
      let mut cargs : List Ty := []
      for a in args do
        let (ca, s') <- resolveConcreteTy fuel' tm tyMap sp a curSt useSubst
        cargs := cargs ++ [ca]
        curSt := s'
      let monoName := mangleInst name cargs
      match findAdtInfo tm name with
      | some adt =>
        if curSt.doneTypes.contains monoName || curSt.activeTypes.contains monoName then
          return (.adt monoName, curSt)
        curSt := { curSt with activeTypes := monoName :: curSt.activeTypes }
        let localMap := adt.typeParams.zip cargs
        let mut mctors : List MonoCtor := []
        for ci in adt.ctors do
          let mut fts : List Ty := []
          for fty in ci.fieldTys do
            let (cf, s') <- resolveConcreteTy fuel' tm localMap sp fty curSt false
            fts := fts ++ [cf]
            curSt := s'
          mctors := mctors ++ [{ name := ci.name, tag := ci.tag, fields := fts }]
        let repr : AdtRepr :=
          if mctors.all (fun c => c.fields.isEmpty) then
            .fieldlessEnum
          else
            match mctors with
            | [single] =>
              match single.fields with
              | [innerTy] =>
                if !tyMentionsAdt monoName innerTy then .unboxedWrapper innerTy
                else .boxedTagged
              | _ => .boxedTagged
            | _ => .boxedTagged
        let madt : MonoAdt := { monoName := monoName, ctors := mctors, repr := repr }
        curSt := { curSt with
          adts := curSt.adts ++ [madt]
          doneTypes := monoName :: curSt.doneTypes
          activeTypes := curSt.activeTypes.filter (· != monoName)
        }
        return (.adt monoName, curSt)
      | none =>
        match findRecordInfo tm name with
        | some rinfo =>
          if curSt.doneTypes.contains monoName || curSt.activeTypes.contains monoName then
            return (.record monoName, curSt)
          curSt := { curSt with activeTypes := monoName :: curSt.activeTypes }
          let localMap := rinfo.typeParams.zip cargs
          let mut mfields : List (String × Ty) := []
          for (fname, fty) in rinfo.fields do
            let (cf, s') <- resolveConcreteTy fuel' tm localMap sp fty curSt false
            mfields := mfields ++ [(fname, cf)]
            curSt := s'
          let mrec : MonoRecord := { monoName := monoName, fields := mfields }
          curSt := { curSt with
            records := curSt.records ++ [mrec]
            doneTypes := monoName :: curSt.doneTypes
            activeTypes := curSt.activeTypes.filter (· != monoName)
          }
          return (.record monoName, curSt)
        | none =>
          throw { span := sp, message := s!"internal monomorphization error: unknown type `{name}`" }

/-- Ensure `Ordering` ADT is registered in `MonoState`. -/
private def ensureOrdering (tm : TModule) (sp : Span) (st : MonoState) :
    Except LowerError (Ty × MonoState) :=
  resolveConcreteTy 64 tm [] sp (.con "Ordering" []) st

/-- Synthesize a Core IR equality expression between `lhs` and `rhs` of concrete type `ty`,
    generating memoized `__eq_<mangled>` helpers for composite ADTs/records/tuples. -/
private def synthesizeEqExpr (fuel : Nat) (tm : TModule) (sp : Span)
    (ty : Ty) (lhs rhs : Atom) (st : MonoState) : Except LowerError (CoreExpr × MonoState) := do
  match fuel with
  | 0 => throw { span := sp, message := "structural Eq synthesis depth exceeded" }
  | fuel' + 1 =>
    match ty with
    | .int => return (.binary .eqInt lhs rhs .bool, st)
    | .byte => return (.binary .eqByte lhs rhs .bool, st)
    | .float => return (.binary .eqFloat lhs rhs .bool, st)
    | .bool => return (.binary .eqBool lhs rhs .bool, st)
    | .char => return (.binary .eqChar lhs rhs .bool, st)
    | .unit => return (.binary .eqUnit lhs rhs .bool, st)
    | .fn _ _ =>
      throw { span := sp, message := "cannot compare function values with `==` or `!=`" }
    | .tuple es =>
      let eqFnName := s!"__eq_{mangleTy ty}"
      let mut curSt := st
      if !curSt.doneEqs.contains eqFnName then
        curSt := { curSt with doneEqs := eqFnName :: curSt.doneEqs }
        let pA := "a_eq"
        let pB := "b_eq"
        let aAtom := Atom.var pA ty
        let bAtom := Atom.var pB ty
        let mut body : CoreExpr := .atom (.boolLit true)
        let mut idx := es.length
        for ety in es.reverse do
          idx := idx - 1
          let (va, s1) := freshName "_ea" curSt
          let (vb, s2) := freshName "_eb" s1
          let (vc, s3) := freshName "_ec" s2
          let (eqField, s4) <- synthesizeEqExpr fuel' tm sp ety (.var va ety) (.var vb ety) s3
          body :=
            .letVal va ety (.tupleProj aAtom idx ety)
              (.letVal vb ety (.tupleProj bAtom idx ety)
                (.letVal vc .bool eqField
                  (.caseBool (.var vc .bool) body (.atom (.boolLit false)) .bool)))
          curSt := s4
        let fn : CoreFn :=
          { name := eqFnName, params := [(pA, ty), (pB, ty)], retTy := .bool, body := body }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      return (.callDirect eqFnName [lhs, rhs] .bool, curSt)
    | .record monoName =>
      let eqFnName := s!"__eq_{monoName}"
      let mut curSt := st
      if !curSt.doneEqs.contains eqFnName then
        curSt := { curSt with doneEqs := eqFnName :: curSt.doneEqs }
        let mrec <-
          match findMonoRecord curSt monoName with
          | some r => pure r
          | none => throw { span := sp, message := s!"internal error: missing mono record `{monoName}`" }
        let pA := "a_eq"
        let pB := "b_eq"
        let aAtom := Atom.var pA ty
        let bAtom := Atom.var pB ty
        let mut body : CoreExpr := .atom (.boolLit true)
        let mut idx := mrec.fields.length
        for (_, fty) in mrec.fields.reverse do
          idx := idx - 1
          let (va, s1) := freshName "_ra" curSt
          let (vb, s2) := freshName "_rb" s1
          let (vc, s3) := freshName "_rc" s2
          let (eqField, s4) <- synthesizeEqExpr fuel' tm sp fty (.var va fty) (.var vb fty) s3
          body :=
            .letVal va fty (.recordProj aAtom monoName idx fty)
              (.letVal vb fty (.recordProj bAtom monoName idx fty)
                (.letVal vc .bool eqField
                  (.caseBool (.var vc .bool) body (.atom (.boolLit false)) .bool)))
          curSt := s4
        let fn : CoreFn :=
          { name := eqFnName, params := [(pA, ty), (pB, ty)], retTy := .bool, body := body }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      return (.callDirect eqFnName [lhs, rhs] .bool, curSt)
    | .adt monoName =>
      let eqFnName := s!"__eq_{monoName}"
      let mut curSt := st
      if !curSt.doneEqs.contains eqFnName then
        curSt := { curSt with doneEqs := eqFnName :: curSt.doneEqs }
        let madt <-
          match findMonoAdt curSt monoName with
          | some a => pure a
          | none => throw { span := sp, message := s!"internal error: missing mono ADT `{monoName}`" }
        let pA := "a_eq"
        let pB := "b_eq"
        let aAtom := Atom.var pA ty
        let bAtom := Atom.var pB ty
        let body <-
          match madt.repr with
          | .fieldlessEnum =>
            let (ta, s1) := freshName "_ta" curSt
            let (tb, s2) := freshName "_tb" s1
            curSt := s2
            pure <|
              .letVal ta .int (.ctorTag aAtom monoName)
                (.letVal tb .int (.ctorTag bAtom monoName)
                  (.binary .eqInt (.var ta .int) (.var tb .int) .bool))
          | .unboxedWrapper innerTy =>
            let (fa, s1) := freshName "_ua" curSt
            let (fb, s2) := freshName "_ub" s1
            let (eqInner, s3) <- synthesizeEqExpr fuel' tm sp innerTy (.var fa innerTy) (.var fb innerTy) s2
            curSt := s3
            pure <|
              .letVal fa innerTy (.ctorProj aAtom monoName 0 0 innerTy)
                (.letVal fb innerTy (.ctorProj bAtom monoName 0 0 innerTy) eqInner)
          | .boxedTagged =>
            let (ta, s1) := freshName "_ta" curSt
            let (tb, s2) := freshName "_tb" s1
            let (sameTag, s3) := freshName "_st" s2
            curSt := s3
            let mut tagBranches : List (Int × CoreExpr) := []
            for ctor in madt.ctors do
              let mut ctorBody : CoreExpr := .atom (.boolLit true)
              let mut idx := ctor.fields.length
              for fty in ctor.fields.reverse do
                idx := idx - 1
                let (fa, sA) := freshName "_fa" curSt
                let (fb, sB) := freshName "_fb" sA
                let (fc, sC) := freshName "_fc" sB
                let (eqF, sD) <- synthesizeEqExpr fuel' tm sp fty (.var fa fty) (.var fb fty) sC
                ctorBody :=
                  .letVal fa fty (.ctorProj aAtom monoName ctor.tag idx fty)
                    (.letVal fb fty (.ctorProj bAtom monoName ctor.tag idx fty)
                      (.letVal fc .bool eqF
                        (.caseBool (.var fc .bool) ctorBody (.atom (.boolLit false)) .bool)))
                curSt := sD
              tagBranches := tagBranches ++ [(Int.ofNat ctor.tag, ctorBody)]
            let switchBody := CoreExpr.caseInt (.var ta .int) tagBranches (.atom (.boolLit false)) .bool
            pure <|
              .letVal ta .int (.ctorTag aAtom monoName)
                (.letVal tb .int (.ctorTag bAtom monoName)
                  (.letVal sameTag .bool (.binary .eqInt (.var ta .int) (.var tb .int) .bool)
                    (.caseBool (.var sameTag .bool) switchBody (.atom (.boolLit false)) .bool)))
        let fn : CoreFn :=
          { name := eqFnName, params := [(pA, ty), (pB, ty)], retTy := .bool, body := body }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      return (.callDirect eqFnName [lhs, rhs] .bool, curSt)

/-- Synthesize a Core IR `compare` expression returning `Ordering` (`LT=0, EQ=1, GT=2`). -/
private def synthesizeCompareExpr (fuel : Nat) (tm : TModule) (sp : Span)
    (ty : Ty) (lhs rhs : Atom) (st : MonoState) : Except LowerError (CoreExpr × MonoState) := do
  match fuel with
  | 0 => throw { span := sp, message := "Ord compare synthesis depth exceeded" }
  | fuel' + 1 =>
    let (ordTy, st0) <- ensureOrdering tm sp st
    match ty with
    | .int => return (.binary .intCompare lhs rhs ordTy, st0)
    | .byte => return (.binary .byteCompare lhs rhs ordTy, st0)
    | .float => return (.binary .floatCompare lhs rhs ordTy, st0)
    | .bool => return (.binary .boolCompare lhs rhs ordTy, st0)
    | .char => return (.binary .charCompare lhs rhs ordTy, st0)
    | .unit => return (.binary .unitCompare lhs rhs ordTy, st0)
    | .fn _ _ => throw { span := sp, message := "cannot compare function values with `Ord`" }
    | .tuple es =>
      let cmpFnName := s!"__cmp_{mangleTy ty}"
      let mut curSt := st0
      if !curSt.doneCmps.contains cmpFnName then
        curSt := { curSt with doneCmps := cmpFnName :: curSt.doneCmps }
        let pA := "a_cmp"
        let pB := "b_cmp"
        let aAtom := Atom.var pA ty
        let bAtom := Atom.var pB ty
        let mut body : CoreExpr := .makeCtor "Ordering" 1 [] ordTy -- EQ
        let mut idx := es.length
        for ety in es.reverse do
          idx := idx - 1
          let (va, s1) := freshName "_ca" curSt
          let (vb, s2) := freshName "_cb" s1
          let (vr, s3) := freshName "_cr" s2
          let (vt, s4) := freshName "_ct" s3
          let (cmpField, s5) <- synthesizeCompareExpr fuel' tm sp ety (.var va ety) (.var vb ety) s4
          body :=
            .letVal va ety (.tupleProj aAtom idx ety)
              (.letVal vb ety (.tupleProj bAtom idx ety)
                (.letVal vr ordTy cmpField
                  (.letVal vt .int (.ctorTag (.var vr ordTy) "Ordering")
                    (.caseInt (.var vt .int) [(1, body)] (.atom (.var vr ordTy)) ordTy))))
          curSt := s5
        let fn : CoreFn :=
          { name := cmpFnName, params := [(pA, ty), (pB, ty)], retTy := ordTy, body := body }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      return (.callDirect cmpFnName [lhs, rhs] ordTy, curSt)
    | .record monoName =>
      let cmpFnName := s!"__cmp_{monoName}"
      let mut curSt := st0
      if !curSt.doneCmps.contains cmpFnName then
        curSt := { curSt with doneCmps := cmpFnName :: curSt.doneCmps }
        let mrec <-
          match findMonoRecord curSt monoName with
          | some r => pure r
          | none => throw { span := sp, message := s!"internal error: missing mono record `{monoName}`" }
        let pA := "a_cmp"
        let pB := "b_cmp"
        let aAtom := Atom.var pA ty
        let bAtom := Atom.var pB ty
        let mut body : CoreExpr := .makeCtor "Ordering" 1 [] ordTy -- EQ
        let mut idx := mrec.fields.length
        for (_, fty) in mrec.fields.reverse do
          idx := idx - 1
          let (va, s1) := freshName "_ra" curSt
          let (vb, s2) := freshName "_rb" s1
          let (vr, s3) := freshName "_rr" s2
          let (vt, s4) := freshName "_rt" s3
          let (cmpField, s5) <- synthesizeCompareExpr fuel' tm sp fty (.var va fty) (.var vb fty) s4
          body :=
            .letVal va fty (.recordProj aAtom monoName idx fty)
              (.letVal vb fty (.recordProj bAtom monoName idx fty)
                (.letVal vr ordTy cmpField
                  (.letVal vt .int (.ctorTag (.var vr ordTy) "Ordering")
                    (.caseInt (.var vt .int) [(1, body)] (.atom (.var vr ordTy)) ordTy))))
          curSt := s5
        let fn : CoreFn :=
          { name := cmpFnName, params := [(pA, ty), (pB, ty)], retTy := ordTy, body := body }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      return (.callDirect cmpFnName [lhs, rhs] ordTy, curSt)
    | .adt monoName =>
      let cmpFnName := s!"__cmp_{monoName}"
      let mut curSt := st0
      if !curSt.doneCmps.contains cmpFnName then
        curSt := { curSt with doneCmps := cmpFnName :: curSt.doneCmps }
        let madt <-
          match findMonoAdt curSt monoName with
          | some a => pure a
          | none => throw { span := sp, message := s!"internal error: missing mono ADT `{monoName}`" }
        let pA := "a_cmp"
        let pB := "b_cmp"
        let aAtom := Atom.var pA ty
        let bAtom := Atom.var pB ty
        let body <-
          match madt.repr with
          | .fieldlessEnum =>
            let (ta, s1) := freshName "_ta" curSt
            let (tb, s2) := freshName "_tb" s1
            curSt := s2
            pure <|
              .letVal ta .int (.ctorTag aAtom monoName)
                (.letVal tb .int (.ctorTag bAtom monoName)
                  (.binary .intCompare (.var ta .int) (.var tb .int) ordTy))
          | .unboxedWrapper innerTy =>
            let (fa, s1) := freshName "_ua" curSt
            let (fb, s2) := freshName "_ub" s1
            let (cmpInner, s3) <- synthesizeCompareExpr fuel' tm sp innerTy (.var fa innerTy) (.var fb innerTy) s2
            curSt := s3
            pure <|
              .letVal fa innerTy (.ctorProj aAtom monoName 0 0 innerTy)
                (.letVal fb innerTy (.ctorProj bAtom monoName 0 0 innerTy) cmpInner)
          | .boxedTagged =>
            let (ta, s1) := freshName "_ta" curSt
            let (tb, s2) := freshName "_tb" s1
            let (tagCmp, s3) := freshName "_tcmp" s2
            let (tagCmpTag, s4) := freshName "_tcmpt" s3
            curSt := s4
            let mut branches : List (Int × CoreExpr) := []
            for ctor in madt.ctors do
              let mut cbody : CoreExpr := .makeCtor "Ordering" 1 [] ordTy -- EQ
              let mut idx := ctor.fields.length
              for fty in ctor.fields.reverse do
                idx := idx - 1
                let (fa, sA) := freshName "_fa" curSt
                let (fb, sB) := freshName "_fb" sA
                let (fr, sC) := freshName "_fr" sB
                let (ft, sD) := freshName "_ft" sC
                let (cmpF, sE) <- synthesizeCompareExpr fuel' tm sp fty (.var fa fty) (.var fb fty) sD
                cbody :=
                  .letVal fa fty (.ctorProj aAtom monoName ctor.tag idx fty)
                    (.letVal fb fty (.ctorProj bAtom monoName ctor.tag idx fty)
                      (.letVal fr ordTy cmpF
                        (.letVal ft .int (.ctorTag (.var fr ordTy) "Ordering")
                          (.caseInt (.var ft .int) [(1, cbody)] (.atom (.var fr ordTy)) ordTy))))
                curSt := sE
              branches := branches ++ [(Int.ofNat ctor.tag, cbody)]
            let sameTagSwitch :=
              CoreExpr.caseInt (.var ta .int) branches (.makeCtor "Ordering" 1 [] ordTy) ordTy
            pure <|
              .letVal ta .int (.ctorTag aAtom monoName)
                (.letVal tb .int (.ctorTag bAtom monoName)
                  (.letVal tagCmp ordTy (.binary .intCompare (.var ta .int) (.var tb .int) ordTy)
                    (.letVal tagCmpTag .int (.ctorTag (.var tagCmp ordTy) "Ordering")
                      (.caseInt (.var tagCmpTag .int) [(1, sameTagSwitch)] (.atom (.var tagCmp ordTy)) ordTy))))
        let fn : CoreFn :=
          { name := cmpFnName, params := [(pA, ty), (pB, ty)], retTy := ordTy, body := body }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      return (.callDirect cmpFnName [lhs, rhs] ordTy, curSt)

/-- Collect free local variables referenced inside a `CoreExpr` (for closure capture conversion). -/
private def freeVarsAtom (bound : List String) (acc : List (String × Ty)) : Atom -> List (String × Ty)
  | .var name ty =>
    if bound.contains name || acc.any (fun (n, _) => n == name) then acc
    else acc ++ [(name, ty)]
  | .intLit _ | .byteLit _ | .floatLit _ | .boolLit _ | .charLit _ | .unitLit => acc

private def freeVarsCore (fuel : Nat) (bound : List String) (acc : List (String × Ty))
    (e : CoreExpr) : List (String × Ty) :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    match e with
    | .atom a => freeVarsAtom bound acc a
    | .unary _ a _ => freeVarsAtom bound acc a
    | .binary _ l r _ => freeVarsAtom bound (freeVarsAtom bound acc l) r
    | .callDirect _ args _ => args.foldl (freeVarsAtom bound) acc
    | .makeClosure _ caps _ => caps.foldl (freeVarsAtom bound) acc
    | .callClosure callee args _ =>
      args.foldl (freeVarsAtom bound) (freeVarsAtom bound acc callee)
    | .makeTuple elems _ => elems.foldl (freeVarsAtom bound) acc
    | .tupleProj t _ _ => freeVarsAtom bound acc t
    | .makeRecord _ fs _ => fs.foldl (freeVarsAtom bound) acc
    | .recordProj t _ _ _ => freeVarsAtom bound acc t
    | .makeCtor _ _ fs _ => fs.foldl (freeVarsAtom bound) acc
    | .ctorTag t _ => freeVarsAtom bound acc t
    | .ctorProj t _ _ _ _ => freeVarsAtom bound acc t
    | .letVal name _ rhs body =>
      let acc1 := freeVarsCore fuel' bound acc rhs
      freeVarsCore fuel' (name :: bound) acc1 body
    | .caseBool scrut onT onF _ =>
      let acc1 := freeVarsAtom bound acc scrut
      let acc2 := freeVarsCore fuel' bound acc1 onT
      freeVarsCore fuel' bound acc2 onF
    | .caseInt scrut brs defB _ =>
      let acc1 := freeVarsAtom bound acc scrut
      let acc2 := brs.foldl (fun a (_, be) => freeVarsCore fuel' bound a be) acc1
      freeVarsCore fuel' bound acc2 defB
    | .trap _ _ => acc

/-- Emit a Core IR expression for a direct call to a built-in qualified operation. -/
private def lowerBuiltinCall (tm : TModule) (op : BuiltinOp) (args : List Atom) (_retTy : Ty)
    (sp : Span) (st : MonoState) : Except LowerError (CoreExpr × MonoState) := do
  let mut curSt := st
  match op with
  | .floatAdd =>
    match args with | [a, b] => return (.binary .floatAdd a b .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.add" }
  | .floatSub =>
    match args with | [a, b] => return (.binary .floatSub a b .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.sub" }
  | .floatMul =>
    match args with | [a, b] => return (.binary .floatMul a b .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.mul" }
  | .floatDiv =>
    match args with | [a, b] => return (.binary .floatDiv a b .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.div" }
  | .floatNeg =>
    match args with | [a] => return (.unary .floatNeg a .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.neg" }
  | .floatAbs =>
    match args with | [a] => return (.unary .floatAbs a .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.abs" }
  | .floatSqrt =>
    match args with | [a] => return (.unary .floatSqrt a .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.sqrt" }
  | .floatLt =>
    match args with | [a, b] => return (.binary .floatLt a b .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.lt" }
  | .floatLe =>
    match args with | [a, b] => return (.binary .floatLe a b .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.le" }
  | .floatGt =>
    match args with | [a, b] => return (.binary .floatGt a b .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.gt" }
  | .floatGe =>
    match args with | [a, b] => return (.binary .floatGe a b .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.ge" }
  | .floatCompare =>
    let (ordTy, s') <- ensureOrdering tm sp curSt
    match args with | [a, b] => return (.binary .floatCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Float.compare" }
  | .floatFromInt =>
    match args with | [a] => return (.unary .floatFromInt a .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.fromInt" }
  | .byteFromInt =>
    let (mbTy, s') <- resolveConcreteTy 64 tm [] sp (.con "Maybe" [.byte]) curSt
    match args with | [a] => return (.unary .byteFromInt a mbTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Byte.fromInt" }
  | .byteToInt =>
    match args with | [a] => return (.unary .byteToInt a .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Byte.toInt" }
  | .byteAdd =>
    match args with | [a, b] => return (.binary .byteAdd a b .byte, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Byte.add" }
  | .byteSub =>
    match args with | [a, b] => return (.binary .byteSub a b .byte, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Byte.sub" }
  | .byteCompare =>
    let (ordTy, s') <- ensureOrdering tm sp curSt
    match args with | [a, b] => return (.binary .byteCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Byte.compare" }
  | .charFromInt =>
    let (mcTy, s') <- resolveConcreteTy 64 tm [] sp (.con "Maybe" [.char]) curSt
    match args with | [a] => return (.unary .charFromInt a mcTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Char.fromInt" }
  | .charToInt =>
    match args with | [a] => return (.unary .charToInt a .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Char.toInt" }
  | .charCompare =>
    let (ordTy, s') <- ensureOrdering tm sp curSt
    match args with | [a, b] => return (.binary .charCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Char.compare" }
  | .intQuot =>
    match args with | [a, b] => return (.binary .intQuot a b .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Int.quot" }
  | .intRem =>
    match args with | [a, b] => return (.binary .intRem a b .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Int.rem" }
  | .intCompare =>
    let (ordTy, s') <- ensureOrdering tm sp curSt
    match args with | [a, b] => return (.binary .intCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Int.compare" }
  | .boolCompare =>
    let (ordTy, s') <- ensureOrdering tm sp curSt
    match args with | [a, b] => return (.binary .boolCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Bool.compare" }
  | .unitCompare =>
    let (ordTy, s') <- ensureOrdering tm sp curSt
    match args with | [a, b] => return (.binary .unitCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Unit.compare" }

/-- Bind an irrefutable `TPat` against a scrutinee `Atom`, extending `RenameEnv` and returning
    `(wrapper, extendedEnv, st)`. Used for `let` bindings, function params, and lambda params. -/
private def bindIrrefutablePat (fuel : Nat) (tm : TModule) (tyMap : List (Nat × Ty))
    (pat : TPat) (scrut : Atom) (env : RenameEnv) (st : MonoState) :
    Except LowerError ((CoreExpr -> CoreExpr) × RenameEnv × MonoState) := do
  match fuel with
  | 0 => throw { span := Span.point { offset := 0, line := 1, col := 1 }, message := "irrefutable pattern lowering depth exceeded" }
  | fuel' + 1 =>
    match pat with
    | .wild _ _ | .unitLit _ | .boolLit _ _ | .intLit _ _ | .charLit _ _ =>
      return (id, env, st)
    | .var orig pty sp =>
      let (cty, st1) <- resolveConcreteTy 64 tm tyMap sp pty st
      let (uniq, st2) := freshName orig st1
      return (fun body => .letVal uniq cty (.atom scrut) body, (orig, uniq, cty) :: env, st2)
    | .tuple elems _ _ =>
      let mut curEnv := env
      let mut curSt := st
      let mut wrap : CoreExpr -> CoreExpr := id
      let elemTys := match scrut.ty with | .tuple ts => ts | _ => []
      let mut idx : Nat := 0
      for (ep, ety) in elems.zip elemTys do
        let (tmp, s1) := freshName "_tup" curSt
        let projWrap : CoreExpr -> CoreExpr := fun k => .letVal tmp ety (.tupleProj scrut idx ety) k
        let (subWrap, nextEnv, s2) <- bindIrrefutablePat fuel' tm tyMap ep (.var tmp ety) curEnv s1
        let prevW := wrap
        wrap := fun k => prevW (projWrap (subWrap k))
        curEnv := nextEnv
        curSt := s2
        idx := idx + 1
      return (wrap, curEnv, curSt)
    | .ctor _ _ _ args pty sp =>
      let (cty, st0) <- resolveConcreteTy 64 tm tyMap sp pty st
      let monoName := match cty with | .adt n => n | _ => ""
      let madt <-
        match findMonoAdt st0 monoName with
        | some a => pure a
        | none => throw { span := sp, message := s!"internal error: missing mono ADT `{monoName}`" }
      let ctorInfo <-
        match madt.ctors with
        | [c] => pure c
        | _ => throw { span := sp, message := s!"internal error: non-single-ctor ADT in irrefutable binding `{monoName}`" }
      let mut curEnv := env
      let mut curSt := st0
      let mut wrap : CoreExpr -> CoreExpr := id
      let mut idx : Nat := 0
      for (ap, fty) in args.zip ctorInfo.fields do
        let (tmp, s1) := freshName "_fld" curSt
        let projWrap : CoreExpr -> CoreExpr :=
          fun k => .letVal tmp fty (.ctorProj scrut monoName ctorInfo.tag idx fty) k
        let (subWrap, nextEnv, s2) <- bindIrrefutablePat fuel' tm tyMap ap (.var tmp fty) curEnv s1
        let prevW := wrap
        wrap := fun k => prevW (projWrap (subWrap k))
        curEnv := nextEnv
        curSt := s2
        idx := idx + 1
      return (wrap, curEnv, curSt)
    | .record _ _ fields pty sp =>
      let (cty, st0) <- resolveConcreteTy 64 tm tyMap sp pty st
      let monoName := match cty with | .record n => n | _ => ""
      let mrec <-
        match findMonoRecord st0 monoName with
        | some r => pure r
        | none => throw { span := sp, message := s!"internal error: missing mono record `{monoName}`" }
      let mut curEnv := env
      let mut curSt := st0
      let mut wrap : CoreExpr -> CoreExpr := id
      for (_, idx, fpat) in fields do
        let fty := match mrec.fields[idx]? with | some (_, t) => t | none => .unit
        let (tmp, s1) := freshName "_rf" curSt
        let projWrap : CoreExpr -> CoreExpr :=
          fun k => .letVal tmp fty (.recordProj scrut monoName idx fty) k
        let (subWrap, nextEnv, s2) <- bindIrrefutablePat fuel' tm tyMap fpat (.var tmp fty) curEnv s1
        let prevW := wrap
        wrap := fun k => prevW (projWrap (subWrap k))
        curEnv := nextEnv
        curSt := s2
      return (wrap, curEnv, curSt)

/-- Compile a list of `(TPat × Atom)` constraints left-to-right against `onMatch` / `onFail`.
    Structurally decreases on `fuel` with zero nested mutual recursion. -/
private def compilePatList (fuel : Nat) (tm : TModule) (tyMap : List (Nat × Ty))
    (work : List (TPat × Atom)) (env : RenameEnv) (resTy : Ty)
    (onMatch : RenameEnv -> MonoState -> Except LowerError (CoreExpr × MonoState))
    (onFail : CoreExpr) (st : MonoState) : Except LowerError (CoreExpr × MonoState) := do
  match fuel with
  | 0 => throw { span := Span.point { offset := 0, line := 1, col := 1 }, message := "pattern compilation depth exceeded" }
  | fuel' + 1 =>
    match work with
    | [] => onMatch env st
    | (pat, scrut) :: rest =>
      match pat with
      | .wild _ _ | .unitLit _ =>
        compilePatList fuel' tm tyMap rest env resTy onMatch onFail st
      | .var orig pty sp =>
        let (cty, st1) <- resolveConcreteTy 64 tm tyMap sp pty st
        let (uniq, st2) := freshName orig st1
        let (body, st3) <- compilePatList fuel' tm tyMap rest ((orig, uniq, cty) :: env) resTy onMatch onFail st2
        return (.letVal uniq cty (.atom scrut) body, st3)
      | .boolLit b _ =>
        let (matched, st1) <- compilePatList fuel' tm tyMap rest env resTy onMatch onFail st
        if b then return (.caseBool scrut matched onFail resTy, st1)
        else return (.caseBool scrut onFail matched resTy, st1)
      | .intLit n _ =>
        let (matched, st1) <- compilePatList fuel' tm tyMap rest env resTy onMatch onFail st
        return (.caseInt scrut [(n, matched)] onFail resTy, st1)
      | .charLit c _ =>
        let (matched, st1) <- compilePatList fuel' tm tyMap rest env resTy onMatch onFail st
        let (cmpV, st2) := freshName "_ch" st1
        return (.letVal cmpV .bool (.binary .eqChar scrut (.charLit c) .bool)
          (.caseBool (.var cmpV .bool) matched onFail resTy), st2)
      | .tuple elems _ _ =>
        let elemTys := match scrut.ty with | .tuple ts => ts | _ => []
        let mut curSt := st
        let mut projs : List (String × Ty × Nat) := []
        let mut subWork : List (TPat × Atom) := []
        let mut idx : Nat := 0
        for (ep, ety) in elems.zip elemTys do
          let (tmp, s1) := freshName "_te" curSt
          curSt := s1
          projs := projs ++ [(tmp, ety, idx)]
          subWork := subWork ++ [(ep, .var tmp ety)]
          idx := idx + 1
        let (inner, stEnd) <- compilePatList fuel' tm tyMap (subWork ++ rest) env resTy onMatch onFail curSt
        let wrapped := projs.reverse.foldl
          (fun acc (tmp, ety, i) => .letVal tmp ety (.tupleProj scrut i ety) acc) inner
        return (wrapped, stEnd)
      | .record _ _ fields pty sp =>
        let (cty, st0) <- resolveConcreteTy 64 tm tyMap sp pty st
        let monoName := match cty with | .record n => n | _ => ""
        let mrec <-
          match findMonoRecord st0 monoName with
          | some r => pure r
          | none => throw { span := sp, message := s!"internal error: missing mono record `{monoName}`" }
        let mut curSt := st0
        let mut projs : List (String × Ty × Nat) := []
        let mut subWork : List (TPat × Atom) := []
        for (_, idx, fpat) in fields do
          let fty := match mrec.fields[idx]? with | some (_, t) => t | none => .unit
          let (tmp, s1) := freshName "_rf" curSt
          curSt := s1
          projs := projs ++ [(tmp, fty, idx)]
          subWork := subWork ++ [(fpat, .var tmp fty)]
        let (inner, stEnd) <- compilePatList fuel' tm tyMap (subWork ++ rest) env resTy onMatch onFail curSt
        let wrapped := projs.reverse.foldl
          (fun acc (tmp, fty, i) => .letVal tmp fty (.recordProj scrut monoName i fty) acc) inner
        return (wrapped, stEnd)
      | .ctor cname _ _ args pty sp =>
        let (cty, st0) <- resolveConcreteTy 64 tm tyMap sp pty st
        let monoName := match cty with | .adt n => n | _ => ""
        let madt <-
          match findMonoAdt st0 monoName with
          | some a => pure a
          | none => throw { span := sp, message := s!"internal error: missing mono ADT `{monoName}`" }
        let ctorInfo <-
          match madt.ctors.find? (fun c => c.name == cname) with
          | some c => pure c
          | none => throw { span := sp, message := s!"internal error: missing ctor `{cname}` in `{monoName}`" }
        let mut curSt := st0
        let mut projs : List (String × Ty × Nat) := []
        let mut subWork : List (TPat × Atom) := []
        let mut idx : Nat := 0
        for (ap, fty) in args.zip ctorInfo.fields do
          let (tmp, s1) := freshName "_cf" curSt
          curSt := s1
          projs := projs ++ [(tmp, fty, idx)]
          subWork := subWork ++ [(ap, .var tmp fty)]
          idx := idx + 1
        let (inner, st1) <- compilePatList fuel' tm tyMap (subWork ++ rest) env resTy onMatch onFail curSt
        let argsMatched := projs.reverse.foldl
          (fun acc (tmp, fty, i) => .letVal tmp fty (.ctorProj scrut monoName ctorInfo.tag i fty) acc) inner
        if madt.ctors.length == 1 then
          return (argsMatched, st1)
        else
          let (tagV, st2) := freshName "_tag" st1
          return (.letVal tagV .int (.ctorTag scrut monoName)
            (.caseInt (.var tagV .int) [(Int.ofNat ctorInfo.tag, argsMatched)] onFail resTy), st2)

mutual
  /-- Monomorphize a top-level function `fnName` at concrete `concreteArgs`, detecting polymorphic recursion. -/
  private def specializeFn (fuel : Nat) (tm : TModule) (fnName : String)
      (concreteArgs : List Ty) (sp : Span) (st : MonoState) :
      Except LowerError (String × MonoState) := do
    match fuel with
    | 0 => throw { span := sp, message := s!"monomorphization depth limit exceeded specializing `{fnName}`" }
    | fuel' + 1 =>
      let monoName := mangleInst fnName concreteArgs
      if st.doneFns.contains monoName then
        return (monoName, st)
      -- Detect polymorphic recursion: `fnName` already active on stack with DIFFERENT concrete args!
      if let some (_, prevArgs) := st.activeFns.find? (fun (n, _) => n == fnName) then
        if prevArgs != concreteArgs then
          let prevStr := String.intercalate ", " (prevArgs.map Ty.render)
          let curStr := String.intercalate ", " (concreteArgs.map Ty.render)
          throw { span := sp, message := s!"polymorphic recursion detected on `{fnName}` (cannot monomorphize `{fnName} [{curStr}]` inside `{fnName} [{prevStr}]`)" }
        else
          return (monoName, st)
      let tf <-
        match findTFn tm fnName with
        | some f => pure f
        | none => throw { span := sp, message := s!"internal error: unknown function `{fnName}`" }
      if tf.quantVars.length != concreteArgs.length then
        throw { span := sp, message := s!"internal error: type-argument count mismatch specializing `{fnName}`" }
      let tyMap := tf.quantVars.zip concreteArgs
      -- Check Eq constraints on any `eqVars` of this polymorphic function!
      for ev in tf.eqVars do
        if let some (_, ct) := tyMap.find? (fun (k, _) => k == ev) then
          checkConcreteEq tm sp ct st

      let mut curSt : MonoState :=
        { st with
          doneFns := monoName :: st.doneFns
          activeFns := (fnName, concreteArgs) :: st.activeFns
        }
      let mut coreParams : List (String × Ty) := []
      let mut env : RenameEnv := []
      let mut paramWrap : CoreExpr -> CoreExpr := id
      for (ppat, pty) in tf.params do
        let (cpty, s1) <- resolveConcreteTy 64 tm tyMap tf.span pty curSt
        let (pname, s2) :=
          match ppat with
          | .var orig _ _ => freshName orig s1
          | _ => freshName "_arg" s1
        coreParams := coreParams ++ [(pname, cpty)]
        match ppat with
        | .var orig _ _ =>
          env := (orig, pname, cpty) :: env
          curSt := s2
        | _ =>
          let (w, nextEnv, s3) <- bindIrrefutablePat 64 tm tyMap ppat (.var pname cpty) env s2
          let prevW := paramWrap
          paramWrap := fun k => prevW (w k)
          env := nextEnv
          curSt := s3
      let (cRetTy, sRet) <- resolveConcreteTy 64 tm tyMap tf.span tf.retTy curSt
      curSt := sRet
      let (rawBody, sBody) <- lowerExpr fuel' tm tyMap env tf.body curSt
      let coreFn : CoreFn :=
        { name := monoName, params := coreParams, retTy := cRetTy, body := paramWrap rawBody }
      let finalSt :=
        { sBody with
          functions := sBody.functions ++ [coreFn]
          activeFns := sBody.activeFns.filter (fun (n, a) => !(n == fnName && a == concreteArgs))
        }
      return (monoName, finalSt)

  /-- Apply a single nested record-update path `(steps, newValAtom)` to `baseAtom`. -/
  private def lowerSingleRecordUpdate (fuel : Nat) (tm : TModule) (tyMap : List (Nat × Ty))
      (baseAtom : Atom) (steps : List ResolvedFieldStep) (valAtom : Atom) (sp : Span)
      (st : MonoState) : Except LowerError (CoreExpr × MonoState) := do
    match fuel with
    | 0 => throw { span := sp, message := "record update nesting too deep" }
    | fuel' + 1 =>
      match steps with
      | [] => return (.atom valAtom, st)
      | step :: rest =>
        let (recTy, st0) <- resolveConcreteTy 64 tm tyMap sp (.con step.recName step.recArgs) st
        let monoName := match recTy with | .record n => n | _ => ""
        let mrec <-
          match findMonoRecord st0 monoName with
          | some r => pure r
          | none => throw { span := sp, message := s!"internal error: missing mono record `{monoName}`" }
        let mut curSt := st0
        let mut fieldAtoms : List Atom := []
        let mut wrap : CoreExpr -> CoreExpr := id
        let mut idx : Nat := 0
        for (_, fty) in mrec.fields do
          if idx == step.fieldIdx then
            match rest with
            | [] =>
              fieldAtoms := fieldAtoms ++ [valAtom]
            | _ =>
              let (oldSub, s1) := freshName "_sub" curSt
              let (newSub, s2) := freshName "_upd" s1
              let (updExpr, s3) <- lowerSingleRecordUpdate fuel' tm tyMap (.var oldSub fty) rest valAtom sp s2
              let prevW := wrap
              wrap := fun k => prevW (.letVal oldSub fty (.recordProj baseAtom monoName idx fty)
                (.letVal newSub fty updExpr k))
              fieldAtoms := fieldAtoms ++ [.var newSub fty]
              curSt := s3
          else
            let (kept, s1) := freshName "_keep" curSt
            let prevW := wrap
            wrap := fun k => prevW (.letVal kept fty (.recordProj baseAtom monoName idx fty) k)
            fieldAtoms := fieldAtoms ++ [.var kept fty]
            curSt := s1
          idx := idx + 1
        return (wrap (.makeRecord monoName fieldAtoms recTy), curSt)

  private def lowerExpr (fuel : Nat) (tm : TModule) (tyMap : List (Nat × Ty))
      (env : RenameEnv) (e : TExpr) (st : MonoState) : Except LowerError (CoreExpr × MonoState) := do
    match fuel with
    | 0 => throw { span := Span.point { offset := 0, line := 1, col := 1 }, message := "internal lowering depth limit exceeded" }
    | fuel' + 1 =>
      let toAtom (sub : TExpr) (curSt : MonoState) :
          Except LowerError ((Atom × (CoreExpr -> CoreExpr)) × MonoState) := do
        let (coreSub, st1) <- lowerExpr fuel' tm tyMap env sub curSt
        match coreSub with
        | .atom a => return ((a, id), st1)
        | other =>
          let (tmp, st2) := freshName "_t" st1
          let t := other.ty
          return ((.var tmp t, fun k => .letVal tmp t other k), st2)

      let lowerGuards (gEnv : RenameEnv) (resTy : Ty) (gs : List TGuardBranch)
          (gSt : MonoState) : Except LowerError (CoreExpr × MonoState) := do
        match gs.reverse with
        | [] => throw { span := Span.point { offset := 0, line := 1, col := 1 }, message := "internal error: empty guard block" }
        | last :: earlier =>
          let (lastBody, st0) <- lowerExpr fuel' tm tyMap gEnv last.body gSt
          let mut acc := lastBody
          let mut curSt := st0
          for g in earlier do
            match g.cond with
            | none =>
              let (b, st1) <- lowerExpr fuel' tm tyMap gEnv g.body curSt
              acc := b
              curSt := st1
            | some condExpr =>
              let (coreCond, st1) <- lowerExpr fuel' tm tyMap gEnv condExpr curSt
              let (coreThen, st2) <- lowerExpr fuel' tm tyMap gEnv g.body st1
              match coreCond with
              | .atom a =>
                acc := .caseBool a coreThen acc resTy
                curSt := st2
              | other =>
                let (tmp, st3) := freshName "_g" st2
                acc := .letVal tmp .bool other (.caseBool (.var tmp .bool) coreThen acc resTy)
                curSt := st3
          return (acc, curSt)

      match e with
      | .intLit n _ => return (.atom (.intLit n), st)
      | .floatLit f _ => return (.atom (.floatLit f), st)
      | .boolLit b _ => return (.atom (.boolLit b), st)
      | .charLit c _ => return (.atom (.charLit c), st)
      | .unitLit _ => return (.atom .unitLit, st)
      | .localVar name _ sp =>
        match lookupRename name env with
        | some (uniq, ty) => return (.atom (.var uniq ty), st)
        | none => throw { span := sp, message := s!"internal lowering error: unbound local `{name}`" }
      | .topRef fnName instArgs ty sp =>
        -- First-class function reference (not directly called): wrap in a 0-capture closure!
        let (fnTy, st0) <- resolveConcreteTy 64 tm tyMap sp ty st
        let mut curSt := st0
        let mut cArgs : List Ty := []
        for a in instArgs do
          let (ca, s') <- resolveConcreteTy 64 tm tyMap sp a curSt
          cArgs := cArgs ++ [ca]
          curSt := s'
        let (monoFn, st1) <- specializeFn fuel' tm fnName cArgs sp curSt
        match fnTy with
        | .fn paramTys retTy =>
          let (cloName, st2) := freshClosureName st1
          let mut pNames : List (String × Ty) := []
          let mut sCur := st2
          for pt in paramTys do
            let (pn, s') := freshName "_cp" sCur
            pNames := pNames ++ [(pn, pt)]
            sCur := s'
          let argAtoms := pNames.map (fun (n, t) => Atom.var n t)
          let cloFn : CoreClosureFn :=
            { name := cloName, captures := [], params := pNames, retTy := retTy
            , body := .callDirect monoFn argAtoms retTy }
          let st3 := { sCur with closures := sCur.closures ++ [cloFn] }
          return (.makeClosure cloName [] fnTy, st3)
        | _ =>
          return (.callDirect monoFn [] fnTy, st1)
      | .builtinRef op ty sp =>
        -- Built-in function used as a first-class value: eta-wrap into a 0-capture closure!
        let (fnTy, st0) <- resolveConcreteTy 64 tm tyMap sp ty st
        match fnTy with
        | .fn paramTys retTy =>
          let (cloName, st1) := freshClosureName st0
          let mut pNames : List (String × Ty) := []
          let mut sCur := st1
          for pt in paramTys do
            let (pn, s') := freshName "_bp" sCur
            pNames := pNames ++ [(pn, pt)]
            sCur := s'
          let argAtoms := pNames.map (fun (n, t) => Atom.var n t)
          let (body, st2) <- lowerBuiltinCall tm op argAtoms retTy sp sCur
          let cloFn : CoreClosureFn :=
            { name := cloName, captures := [], params := pNames, retTy := retTy, body := body }
          let st3 := { st2 with closures := st2.closures ++ [cloFn] }
          return (.makeClosure cloName [] fnTy, st3)
        | _ => throw { span := sp, message := "internal error: non-function builtin ref" }
      | .derivedCompareRef typeName _instArgs ty sp =>
        let (fnTy, st0) <- resolveConcreteTy 64 tm tyMap sp ty st
        match fnTy with
        | .fn [tA, tB] retTy =>
          let (cloName, st1) := freshClosureName st0
          let (pa, st2) := freshName "_ca" st1
          let (pb, st3) := freshName "_cb" st2
          let (body, st4) <- synthesizeCompareExpr 64 tm sp tA (.var pa tA) (.var pb tB) st3
          let cloFn : CoreClosureFn :=
            { name := cloName, captures := [], params := [(pa, tA), (pb, tB)], retTy := retTy, body := body }
          let st5 := { st4 with closures := st4.closures ++ [cloFn] }
          return (.makeClosure cloName [] fnTy, st5)
        | _ => throw { span := sp, message := s!"internal error: malformed derived compare ref for `{typeName}`" }
      | .ctorVal cname _ _ args ty sp =>
        let (cty, st0) <- resolveConcreteTy 64 tm tyMap sp ty st
        let monoName := match cty with | .adt n => n | _ => ""
        let madt <-
          match findMonoAdt st0 monoName with
          | some a => pure a
          | none => throw { span := sp, message := s!"internal error: missing mono ADT `{monoName}`" }
        let ctorInfo <-
          match madt.ctors.find? (fun c => c.name == cname) with
          | some c => pure c
          | none => throw { span := sp, message := s!"internal error: missing ctor `{cname}`" }
        let mut curSt := st0
        let mut argAtoms : List Atom := []
        let mut wrap : CoreExpr -> CoreExpr := id
        for a in args do
          let ((atA, wA), s1) <- toAtom a curSt
          argAtoms := argAtoms ++ [atA]
          let prevW := wrap
          wrap := fun k => prevW (wA k)
          curSt := s1
        return (wrap (.makeCtor monoName ctorInfo.tag argAtoms cty), curSt)
      | .tupleLit elems ty sp =>
        let (cty, st0) <- resolveConcreteTy 64 tm tyMap sp ty st
        let mut curSt := st0
        let mut elemAtoms : List Atom := []
        let mut wrap : CoreExpr -> CoreExpr := id
        for el in elems do
          let ((atE, wE), s1) <- toAtom el curSt
          elemAtoms := elemAtoms ++ [atE]
          let prevW := wrap
          wrap := fun k => prevW (wE k)
          curSt := s1
        return (wrap (.makeTuple elemAtoms cty), curSt)
      | .recordLit _ _ fields ty sp =>
        let (cty, st0) <- resolveConcreteTy 64 tm tyMap sp ty st
        let monoName := match cty with | .record n => n | _ => ""
        let mut curSt := st0
        let mut fieldAtoms : List Atom := []
        let mut wrap : CoreExpr -> CoreExpr := id
        for (_, fe) in fields do
          let ((atF, wF), s1) <- toAtom fe curSt
          fieldAtoms := fieldAtoms ++ [atF]
          let prevW := wrap
          wrap := fun k => prevW (wF k)
          curSt := s1
        return (wrap (.makeRecord monoName fieldAtoms cty), curSt)
      | .fieldAccess target recName recArgs _ fieldIdx ty sp =>
        let (recTy, st0) <- resolveConcreteTy 64 tm tyMap sp (.con recName recArgs) st
        let (fTy, st1) <- resolveConcreteTy 64 tm tyMap sp ty st0
        let monoName := match recTy with | .record n => n | _ => ""
        let ((atTarget, wrap), st2) <- toAtom target st1
        return (wrap (.recordProj atTarget monoName fieldIdx fTy), st2)
      | .recordUpdate base _ _ updates ty sp =>
        let (recTy, st0) <- resolveConcreteTy 64 tm tyMap sp ty st
        let ((atBase, wrapBase), st1) <- toAtom base st0
        let mut curAtom := atBase
        let mut wrap := wrapBase
        let mut curSt := st1
        for (steps, valExpr) in updates do
          let ((atVal, wVal), s1) <- toAtom valExpr curSt
          let (updExpr, s2) <- lowerSingleRecordUpdate 64 tm tyMap curAtom steps atVal sp s1
          let (nextVar, s3) := freshName "_ru" s2
          let prevW := wrap
          wrap := fun k => prevW (wVal (.letVal nextVar recTy updExpr k))
          curAtom := .var nextVar recTy
          curSt := s3
        return (wrap (.atom curAtom), curSt)
      | .lambda params body ty sp =>
        let (fnTy, st0) <- resolveConcreteTy 64 tm tyMap sp ty st
        let (cloName, st1) := freshClosureName st0
        let mut curSt := st1
        let mut cloParams : List (String × Ty) := []
        let mut bodyEnv := env
        let mut paramWrap : CoreExpr -> CoreExpr := id
        for (ppat, pty) in params do
          let (cpty, s1) <- resolveConcreteTy 64 tm tyMap sp pty curSt
          let (pname, s2) :=
            match ppat with
            | .var orig _ _ => freshName orig s1
            | _ => freshName "_lp" s1
          cloParams := cloParams ++ [(pname, cpty)]
          match ppat with
          | .var orig _ _ =>
            bodyEnv := (orig, pname, cpty) :: bodyEnv
            curSt := s2
          | _ =>
            let (w, nextEnv, s3) <- bindIrrefutablePat 64 tm tyMap ppat (.var pname cpty) bodyEnv s2
            let prevW := paramWrap
            paramWrap := fun k => prevW (w k)
            bodyEnv := nextEnv
            curSt := s3
        let (rawBody, st2) <- lowerExpr fuel' tm tyMap bodyEnv body curSt
        let fullBody := paramWrap rawBody
        let boundNames := cloParams.map Prod.fst
        let captures := freeVarsCore 2048 boundNames [] fullBody
        let retTy := match fnTy with | .fn _ r => r | other => other
        let cloFn : CoreClosureFn :=
          { name := cloName, captures := captures, params := cloParams, retTy := retTy, body := fullBody }
        let capAtoms := captures.map (fun (n, t) => Atom.var n t)
        let st3 := { st2 with closures := st2.closures ++ [cloFn] }
        return (.makeClosure cloName capAtoms fnTy, st3)
      | .call callee args retTy sp =>
        let (cRet, st0) <- resolveConcreteTy 64 tm tyMap sp retTy st
        -- Lower all argument expressions left-to-right first
        let mut curSt := st0
        let mut argAtoms : List Atom := []
        let mut wrap : CoreExpr -> CoreExpr := id
        for a in args do
          let ((atA, wA), s1) <- toAtom a curSt
          argAtoms := argAtoms ++ [atA]
          let prevW := wrap
          wrap := fun k => prevW (wA k)
          curSt := s1
        match callee with
        | .topRef fnName instArgs _ fnSp =>
          -- Direct call to monomorphized top-level function (zero closure overhead!)
          let mut cArgs : List Ty := []
          for a in instArgs do
            let (ca, s') <- resolveConcreteTy 64 tm tyMap fnSp a curSt
            cArgs := cArgs ++ [ca]
            curSt := s'
          let (monoFn, st1) <- specializeFn fuel' tm fnName cArgs sp curSt
          return (wrap (.callDirect monoFn argAtoms cRet), st1)
        | .builtinRef op _ _ =>
          let (bExpr, st1) <- lowerBuiltinCall tm op argAtoms cRet sp curSt
          return (wrap bExpr, st1)
        | .derivedCompareRef _ _ _ _ =>
          match argAtoms with
          | [a1, a2] =>
            let (cmpExpr, st1) <- synthesizeCompareExpr 64 tm sp a1.ty a1 a2 curSt
            return (wrap cmpExpr, st1)
          | _ => throw { span := sp, message := "arity mismatch calling derived compare" }
        | otherCallee =>
          let ((atCallee, wCallee), st1) <- toAtom otherCallee curSt
          return (wCallee (wrap (.callClosure atCallee argAtoms cRet)), st1)
      | .unary op arg ty sp =>
        let (cTy, st0) <- resolveConcreteTy 64 tm tyMap sp ty st
        let ((aArg, wrap), st1) <- toAtom arg st0
        let cop := match op with | .neg => CoreUnOp.neg | .not => CoreUnOp.not
        return (wrap (.unary cop aArg cTy), st1)
      | .binary .and lhs rhs _ _ _ =>
        let ((aLhs, wrapL), st1) <- toAtom lhs st
        let (coreRhs, st2) <- lowerExpr fuel' tm tyMap env rhs st1
        return (wrapL (.caseBool aLhs coreRhs (.atom (.boolLit false)) .bool), st2)
      | .binary .or lhs rhs _ _ _ =>
        let ((aLhs, wrapL), st1) <- toAtom lhs st
        let (coreRhs, st2) <- lowerExpr fuel' tm tyMap env rhs st1
        return (wrapL (.caseBool aLhs (.atom (.boolLit true)) coreRhs .bool), st2)
      | .binary .eq lhs rhs operandTy _ sp =>
        let (cOpTy, st0) <- resolveConcreteTy 64 tm tyMap sp operandTy st
        checkConcreteEq tm sp cOpTy st0
        let ((aLhs, wrapL), st1) <- toAtom lhs st0
        let ((aRhs, wrapR), st2) <- toAtom rhs st1
        let (eqExpr, st3) <- synthesizeEqExpr 64 tm sp cOpTy aLhs aRhs st2
        return (wrapL (wrapR eqExpr), st3)
      | .binary .neq lhs rhs operandTy _ sp =>
        let (cOpTy, st0) <- resolveConcreteTy 64 tm tyMap sp operandTy st
        checkConcreteEq tm sp cOpTy st0
        let ((aLhs, wrapL), st1) <- toAtom lhs st0
        let ((aRhs, wrapR), st2) <- toAtom rhs st1
        let (eqExpr, st3) <- synthesizeEqExpr 64 tm sp cOpTy aLhs aRhs st2
        let (tmp, st4) := freshName "_eq" st3
        return (wrapL (wrapR (.letVal tmp .bool eqExpr (.unary .not (.var tmp .bool) .bool))), st4)
      | .binary op lhs rhs _ resTy sp =>
        let (cResTy, st0) <- resolveConcreteTy 64 tm tyMap sp resTy st
        let cop <-
          match op with
          | .add => pure CoreBinOp.add
          | .sub => pure CoreBinOp.sub
          | .mul => pure CoreBinOp.mul
          | .div => pure CoreBinOp.div
          | .mod => pure CoreBinOp.mod
          | .lt => pure CoreBinOp.lt
          | .le => pure CoreBinOp.le
          | .gt => pure CoreBinOp.gt
          | .ge => pure CoreBinOp.ge
          | .eq | .neq | .and | .or | .pipe =>
            throw { span := sp, message := "internal error: unexpected binary operator in lowering" }
        let ((aLhs, wrapL), st1) <- toAtom lhs st0
        let ((aRhs, wrapR), st2) <- toAtom rhs st1
        return (wrapL (wrapR (.binary cop aLhs aRhs cResTy)), st2)
      | .letIn binds body _ _ =>
        let mut curEnv := env
        let mut curSt := st
        let mut wrap : CoreExpr -> CoreExpr := id
        for b in binds do
          let (coreRhs, st1) <- lowerExpr fuel' tm tyMap curEnv b.rhs curSt
          let (rhsTy, st2) <- resolveConcreteTy 64 tm tyMap (Span.point { offset := 0, line := 1, col := 1 }) b.patTy st1
          match b.pat with
          | .var orig _ _ =>
            let (uniq, s3) := freshName orig st2
            let prevW := wrap
            wrap := fun k => prevW (.letVal uniq rhsTy coreRhs k)
            curEnv := (orig, uniq, rhsTy) :: curEnv
            curSt := s3
          | .wild _ _ | .unitLit _ =>
            let (uniq, s3) := freshName "_ign" st2
            let prevW := wrap
            wrap := fun k => prevW (.letVal uniq rhsTy coreRhs k)
            curSt := s3
          | pat =>
            let (tmp, s3) := freshName "_let" st2
            let (patWrap, nextEnv, s4) <- bindIrrefutablePat 64 tm tyMap pat (.var tmp rhsTy) curEnv s3
            let prevW := wrap
            wrap := fun k => prevW (.letVal tmp rhsTy coreRhs (patWrap k))
            curEnv := nextEnv
            curSt := s4
        let (coreBody, stEnd) <- lowerExpr fuel' tm tyMap curEnv body curSt
        return (wrap coreBody, stEnd)
      | .caseGuards guards resTy sp =>
        let (cResTy, st0) <- resolveConcreteTy 64 tm tyMap sp resTy st
        lowerGuards env cResTy guards st0
      | .caseOf scrut _ arms resTy sp =>
        let (cResTy, st0) <- resolveConcreteTy 64 tm tyMap sp resTy st
        let ((aScrut, wrapScrut), st1) <- toAtom scrut st0
        let lowerArmBody (arm : TCaseArm) (armEnv : RenameEnv) (s0 : MonoState) :
            Except LowerError (CoreExpr × MonoState) :=
          match arm.body with
          | some b => lowerExpr fuel' tm tyMap armEnv b s0
          | none => lowerGuards armEnv cResTy arm.guards s0
        -- Fold arms from last to first (last arm's fallback is unreachable trap by Maranget exhaustiveness)
        let mut curFail : CoreExpr := .trap .intOverflow cResTy
        let mut curSt := st1
        for arm in arms.reverse do
          let (armExpr, sNext) <- compilePatList 128 tm tyMap [(arm.pat, aScrut)] env cResTy
            (fun armEnv sA => lowerArmBody arm armEnv sA) curFail curSt
          curFail := armExpr
          curSt := sNext
        return (wrapScrut curFail, curSt)
end

def lowerModule (tm : TModule) : Except LowerError CoreProgram := do
  let initSt : MonoState :=
    { nextTemp := 0
    , nextClosure := 0
    , adts := []
    , records := []
    , functions := []
    , closures := []
    , doneFns := []
    , activeFns := []
    , doneTypes := []
    , activeTypes := []
    , doneEqs := []
    , doneCmps := []
    }
  let mut st := initSt
  -- Specialize `main` (and all transitively reachable polymorphic instantiations) first.
  match findTFn tm "main" with
  | some mf =>
    if !mf.quantVars.isEmpty then
      throw { span := mf.span, message := "`main` cannot be polymorphic" }
    let (_, st1) <- specializeFn 512 tm "main" [] mf.span st
    st := st1
  | none =>
    -- Library module without `main`: specialize all monomorphic top-level functions.
    for f in tm.functions do
      if f.quantVars.isEmpty then
        let (_, st1) <- specializeFn 512 tm f.name [] f.span st
        st := st1
  return {
    layer := tm.layer
    moduleName := tm.name
    exports := tm.exports
    adts := st.adts
    records := st.records
    functions := st.functions
    closures := st.closures
  }

end Xylem.Core
