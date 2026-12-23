import Xylem.Core.TypeCheck
import Xylem.Core.HolKernel

namespace Xylem.Core

/-!
Layer 1 (`core`) & Layer 2 (`pure`) HOL Exporter and Automatic Trap-Freedom / Termination /
Precondition Verification Condition (VC) Generator (SPEC.md Sections 1, 5.3, 7).
- Pure, total, proof-friendly Lean 4 (zero `Id.run`, zero `let mut`, zero `partial`).
- Completely erases read-only lifetimes (`&'a T` → `T`), `&expr` → `expr`, and `copy expr` → `expr`.
- Exports all ADTs, records, and pure functional definitions into `HolTheory`.
- For `core` modules, automatically emits a closed HOL `ProofObligation` for EVERY potentially
  trapping operation (Int overflow, Euclidean div/mod zero & `i64Min / -1`, Byte overflow,
  Float finiteness, Array/Arena/String bounds), every `decreases` recursive call, and every
  call-site `requires` precondition—exposing `case`/guard AND short-circuit `&&`/`||` LHS
  assumptions automatically.
- For `pure` modules, exports `HolTheory` cleanly with zero mandatory trap VCs so optional
  lightweight structural/safety theorems can be proved in sibling `.hol` files.
-/

structure FnPrecond where
  fnName : String
  params : List (String × HolTy)
  prop : HolTerm
  deriving Repr, BEq

structure ProofObligation where
  name : String
  fnName : String
  kind : String
  span : Span
  goal : HolTerm
  deriving Repr

structure HolModuleExport where
  moduleName : String
  layer : Layer
  theory : HolTheory
  obligations : List ProofObligation
  deriving Repr

private def stripCanonPrefix (canon : String) : String :=
  match canon.splitOn "$" with
  | [_, rest] => rest
  | _ => canon

/-- Translate an `InferTy` to a lifetime-erased `HolTy`. -/
def inferTyToHol (fuel : Nat) (s : Subst) (t : InferTy) : HolTy :=
  match fuel with
  | 0 => .unit
  | fuel' + 1 =>
    match applySubst s t with
    | .int => .int
    | .byte => .byte
    | .float => .float
    | .bool => .bool
    | .char => .char
    | .string => .string
    | .unit => .unit
    | .console => .adt "Console" []
    | .file => .adt "File" []
    | .array e => .array (inferTyToHol fuel' s e)
    | .arena e => .arena (inferTyToHol fuel' s e)
    | .borrow _ inner => inferTyToHol fuel' s inner -- Lifetimes erased completely!
    | .tuple es => .tuple (es.map (inferTyToHol fuel' s))
    | .con name _ args => .adt (stripCanonPrefix name) (args.map (inferTyToHol fuel' s))
    | .fn ps ret =>
      let r := inferTyToHol fuel' s ret
      ps.foldr (fun p acc => .arrow (inferTyToHol fuel' s p) acc) r
    | .tVar id => .tvar s!"a{id}"

private def adtInfoToHol (adt : AdtInfo) : HolAdtDef :=
  let tvNames := adt.typeParams.map (fun id => s!"a{id}")
  let ctors := adt.ctors.map fun ci =>
    { name := ci.name
    , fieldTys := ci.fieldTys.map (inferTyToHol 64 []) : HolCtorDef }
  { name := adt.displayName, typeParams := tvNames, ctors := ctors }

private def recordInfoToHol (r : RecordInfo) : HolAdtDef :=
  let tvNames := r.typeParams.map (fun id => s!"a{id}")
  let ctor : HolCtorDef :=
    { name := r.displayName
    , fieldTys := r.fields.map (fun (_, fty) => inferTyToHol 64 [] fty) }
  { name := r.displayName, typeParams := tvNames, ctors := [ctor] }

private def patParamInfo (s : Subst) (p : TPat) (ty : InferTy) (idx : Nat) : String × HolTy :=
  let hty := inferTyToHol 64 s ty
  match p with
  | .var name _ _ => (name, hty)
  | _ => (s!"_p{idx}", hty)

private def findFnDisplay (tm : TModule) (canonName : String) : String :=
  match tm.functions.find? (fun f => f.name == canonName) with
  | some f => f.displayName
  | none => stripCanonPrefix canonName

/-- Translate a `TExpr` into a pure functional, lifetime-erased `HolTerm`. -/
def texprToHol (fuel : Nat) (tm : TModule) (env : List (String × HolTerm)) (e : TExpr) : HolTerm :=
  match fuel with
  | 0 => .const "_fuel" .unit
  | fuel' + 1 =>
    match e with
    | .intLit n _ => .intLit n
    | .floatLit f _ => .floatLit (toString f) f
    | .boolLit b _ => .boolLit b
    | .charLit c _ => .intLit (Int.ofNat c.toNat)
    | .stringLit str _ => .strLit str
    | .unitLit _ => .const "()" .unit
    | .localVar name ty _ =>
      match env.find? (fun (k, _) => k == name) with
      | some (_, repl) => repl
      | none => .var name (inferTyToHol 64 tm.subst ty)
    | .topRef fnName _ ty _ =>
      .const (findFnDisplay tm fnName) (inferTyToHol 64 tm.subst ty)
    | .foreignRef fnName _ ty _ =>
      .const (stripCanonPrefix fnName) (inferTyToHol 64 tm.subst ty)
    | .builtinRef op _ ty _ =>
      .const (toString (repr op)) (inferTyToHol 64 tm.subst ty)
    | .derivedCompareRef tname _ ty _ =>
      .const s!"{stripCanonPrefix tname}.compare" (inferTyToHol 64 tm.subst ty)
    | .borrow target _ _ => texprToHol fuel' tm env target
    | .copyExpr target _ _ _ => texprToHol fuel' tm env target
    | .ctorVal cname tname _ args ty _ =>
      .ctorApp (stripCanonPrefix tname) cname (args.map (texprToHol fuel' tm env)) (inferTyToHol 64 tm.subst ty)
    | .tupleLit elems ty _ =>
      .ctorApp "_Tuple" "_Tuple" (elems.map (texprToHol fuel' tm env)) (inferTyToHol 64 tm.subst ty)
    | .arrayLit elems elemTy _ _ =>
      let ety := inferTyToHol 64 tm.subst elemTy
      .ctorApp "_Array" "_Array" (elems.map (texprToHol fuel' tm env)) (.array ety)
    | .recordLit tname _ fields ty _ =>
      let dn := stripCanonPrefix tname
      .ctorApp dn dn (fields.map (fun (_, fe) => texprToHol fuel' tm env fe)) (inferTyToHol 64 tm.subst ty)
    | .fieldAccess target _ recName _ fieldName _ ty _ =>
      let tH := texprToHol fuel' tm env target
      let fty := inferTyToHol 64 tm.subst ty
      let rty := match holTermTy? 64 tH with | some rt => rt | none => .adt (stripCanonPrefix recName) []
      .app (.const s!"{stripCanonPrefix recName}.{fieldName}" (.arrow rty fty)) tH
    | .recordUpdate base recName _ updates ty _ =>
      let bH := texprToHol fuel' tm env base
      let rty := inferTyToHol 64 tm.subst ty
      updates.foldl (fun acc (steps, ve) =>
        let vH := texprToHol fuel' tm env ve
        let pathStr := String.intercalate "." (steps.map (·.fieldName))
        let vty := match holTermTy? 64 vH with | some vt => vt | none => .unit
        .app (.app (.const s!"{stripCanonPrefix recName}.set_{pathStr}" (.arrow rty (.arrow vty rty))) acc) vH) bH
    | .lambda params body _ _ =>
      let hParams := (List.range params.length).zip params |>.map fun (i, (p, pty)) => patParamInfo tm.subst p pty i
      let bH := texprToHol fuel' tm env body
      hParams.foldr (fun (pn, pt) acc => .lam pn pt acc) bH
    | .unary op arg _ _ =>
      let aH := texprToHol fuel' tm env arg
      match op with
      | .neg => .neg aH
      | .not => .not aH
    | .binary op lhs rhs _ _ _ =>
      let lH := texprToHol fuel' tm env lhs
      let rH := texprToHol fuel' tm env rhs
      match op with
      | .add => .add lH rH
      | .sub => .sub lH rH
      | .mul => .mul lH rH
      | .div => .ediv lH rH
      | .mod => .emod lH rH
      | .eq => .eq lH rH
      | .neq => .neq lH rH
      | .lt => .lt lH rH
      | .le => .le lH rH
      | .gt => .gt lH rH
      | .ge => .ge lH rH
      | .and => .and lH rH
      | .or => .or lH rH
      | .pipe => .app rH lH
    | .call callee args retTy _ =>
      let argHs := args.map (texprToHol fuel' tm env)
      let rty := inferTyToHol 64 tm.subst retTy
      match callee with
      | .builtinRef op _ _ _ =>
        match op, argHs with
        | .floatAdd, [a, b] => .floatAdd a b
        | .floatSub, [a, b] => .floatSub a b
        | .floatMul, [a, b] => .floatMul a b
        | .floatDiv, [a, b] => .floatDiv a b
        | .floatNeg, [a] => .floatNeg a
        | .floatAbs, [a] => .floatAbs a
        | .floatSqrt, [a] => .floatSqrt a
        | .floatFromInt, [a] => .floatFromInt a
        | .floatLt, [a, b] => .floatLt a b
        | .floatLe, [a, b] => .floatLe a b
        | .floatGt, [a, b] => .floatLt b a
        | .floatGe, [a, b] => .floatLe b a
        | .intQuot, [a, b] => .app (.app (.const "Int.quot" (.arrow .int (.arrow .int .int))) a) b
        | .intRem, [a, b] => .app (.app (.const "Int.rem" (.arrow .int (.arrow .int .int))) a) b
        | .byteToInt, [a] => .app (.const "Byte.toInt" (.arrow .byte .int)) a
        | .byteAdd, [a, b] => .add a b
        | .byteSub, [a, b] => .sub a b
        | .stringLength, [a] => .strLen a
        | .stringByteAt, [a, b] => .app (.app (.const "String.byteAt" (.arrow .string (.arrow .int .byte))) a) b
        | .arrayLength, [a] =>
          let ety := match holTermTy? 64 a with | some (.array e) => e | _ => .int
          .arrLen ety a
        | .arrayGet, [a, i] =>
          let ety := match holTermTy? 64 a with | some (.array e) => e | _ => rty
          .app (.app (.const "Array.get" (.arrow (.array ety) (.arrow .int ety))) a) i
        | .arenaLen, [a] =>
          let ety := match holTermTy? 64 a with | some (.arena e) => e | _ => .int
          .arnLen ety a
        | .arenaGet, [a, i] =>
          let ety := match holTermTy? 64 a with | some (.arena e) => e | _ => rty
          .app (.app (.const "Arena.get" (.arrow (.arena ety) (.arrow .int ety))) a) i
        | _, _ =>
          let cH := texprToHol fuel' tm env callee
          HolTerm.mkAppChain cH argHs
      | .topRef fnName _ fnTy _ =>
        let hFnTy := inferTyToHol 64 tm.subst fnTy
        HolTerm.mkAppChain (.const (findFnDisplay tm fnName) hFnTy) argHs
      | _ =>
        let cH := texprToHol fuel' tm env callee
        HolTerm.mkAppChain cH argHs
    | .letIn binds body _ _ =>
      let env' := binds.foldl (fun curEnv b =>
        let rH := texprToHol fuel' tm curEnv b.rhs
        match b.pat with
        | .var vn _ _ => (vn, rH) :: curEnv
        | _ => curEnv) env
      texprToHol fuel' tm env' body
    | .caseGuards guards _ _ =>
      match guards.reverse with
      | [] => .const "_emptyGuard" .unit
      | last :: earlier =>
        let lastH := texprToHol fuel' tm env last.body
        earlier.foldl (fun acc g =>
          let bH := texprToHol fuel' tm env g.body
          match g.cond with
          | some c => .ite (texprToHol fuel' tm env c) bH acc
          | none => bH) lastH
    | .caseOf scrut scrutTy _ arms resTy _ =>
      let sH := texprToHol fuel' tm env scrut
      let hScrutTy := inferTyToHol 64 tm.subst scrutTy
      let hResTy := inferTyToHol 64 tm.subst resTy
      let armBodyHol (armEnv : List (String × HolTerm)) (arm : TCaseArm) : HolTerm :=
        match arm.body with
        | some b => texprToHol fuel' tm armEnv b
        | none =>
          match arm.guards.reverse with
          | [] => .const "_emptyGuard" hResTy
          | last :: earlier =>
            let lastH := texprToHol fuel' tm armEnv last.body
            earlier.foldl (fun acc g =>
              let bH := texprToHol fuel' tm armEnv g.body
              match g.cond with
              | some c => .ite (texprToHol fuel' tm armEnv c) bH acc
              | none => bH) lastH
      -- If every arm is a flat constructor pattern on an ADT, emit native `.matchCtor`!
      let isPureCtorMatch :=
        match hScrutTy with
        | .adt _ _ =>
          arms.all fun a =>
            match a.pat with
            | .ctor _ _ _ subPats _ _ =>
              subPats.all (fun sp => match sp with | .var _ _ _ | .wild _ _ => true | _ => false)
            | _ => false
        | _ => false
      if isPureCtorMatch then
        let adtName := match hScrutTy with | .adt n _ => n | _ => ""
        let hArms := arms.map fun arm =>
          match arm.pat with
          | .ctor cname _ _ subPats _ _ =>
            let ps := (List.range subPats.length).zip subPats |>.map fun (i, sp) =>
              match sp with
              | .var vn pty _ => (vn, inferTyToHol 64 tm.subst pty)
              | .wild pty _ => (s!"_w{i}", inferTyToHol 64 tm.subst pty)
              | _ => (s!"_p{i}", .unit)
            let pNames := ps.map Prod.fst
            let armEnv := env.filter (fun (k, _) => !pNames.contains k)
            (cname, ps, armBodyHol armEnv arm)
          | _ => ("_", [], armBodyHol env arm)
        .matchCtor sH adtName hArms hResTy
      else
        -- General `Bool`/`Int`/`Char`/wildcard `case`: fold arms into nested `ite`!
        match arms.reverse with
        | [] => .const "_emptyCase" hResTy
        | last :: earlier =>
          let bindArmEnv (arm : TCaseArm) : List (String × HolTerm) :=
            match arm.pat with
            | .var vn _ _ => (vn, sH) :: env
            | _ => env
          let lastH := armBodyHol (bindArmEnv last) last
          earlier.foldl (fun acc arm =>
            let aEnv := bindArmEnv arm
            let bH := armBodyHol aEnv arm
            match arm.pat with
            | .boolLit true _ => .ite sH bH acc
            | .boolLit false _ => .ite (.not sH) bH acc
            | .intLit n _ => .ite (.eq sH (.intLit n)) bH acc
            | .charLit c _ => .ite (.eq sH (.intLit (Int.ofNat c.toNat))) bH acc
            | .wild _ _ | .var _ _ _ | .unitLit _ => bH
            | _ => bH) lastH

private structure RawVC where
  kind : String
  span : Span
  hyps : List HolTerm
  prop : HolTerm

/-- Collect all trap-freedom, `decreases`, and call-site precondition VCs across a `TExpr`
    in a Layer 1 `core` function, tracking exact path assumptions (`case`, guards, `&&`, `||`, `let`). -/
private def collectExprVCs (fuel : Nat) (tm : TModule) (caller : TFn)
    (preconds : List FnPrecond) (env : List (String × HolTerm)) (pathHyps : List HolTerm)
    (e : TExpr) : List RawVC :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    let toH (sub : TExpr) : HolTerm := texprToHol 128 tm env sub
    let mk (kind : String) (sp : Span) (prop : HolTerm) : RawVC :=
      { kind := kind, span := sp, hyps := pathHyps, prop := prop }
    let walkList (xs : List TExpr) : List RawVC :=
      xs.foldl (fun acc x => acc ++ collectExprVCs fuel' tm caller preconds env pathHyps x) []
    match e with
    | .intLit _ _ | .floatLit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
    | .localVar _ _ _ | .topRef _ _ _ _ | .foreignRef _ _ _ _ | .builtinRef _ _ _ _
    | .derivedCompareRef _ _ _ _ => []
    | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ | .arrayLit args _ _ _ => walkList args
    | .recordLit _ _ fs _ _ => walkList (fs.map Prod.snd)
    | .fieldAccess t _ _ _ _ _ _ _ | .borrow t _ _ | .copyExpr t _ _ _ =>
      collectExprVCs fuel' tm caller preconds env pathHyps t
    | .recordUpdate b _ _ us _ _ =>
      collectExprVCs fuel' tm caller preconds env pathHyps b ++ walkList (us.map Prod.snd)
    | .lambda _ body _ _ =>
      collectExprVCs fuel' tm caller preconds env pathHyps body
    | .unary op arg _ sp =>
      let subVCs := collectExprVCs fuel' tm caller preconds env pathHyps arg
      match op with
      | .neg => subVCs ++ [mk "int_overflow" sp (HolTerm.inI64 (.neg (toH arg)))]
      | .not => subVCs
    | .binary .and l r _ _ _ =>
      -- Short-circuit `&&`: LHS condition is exposed as a path assumption on RHS VCs (SPEC.md Section 1)!
      let lVCs := collectExprVCs fuel' tm caller preconds env pathHyps l
      let rVCs := collectExprVCs fuel' tm caller preconds env (pathHyps ++ [toH l]) r
      lVCs ++ rVCs
    | .binary .or l r _ _ _ =>
      -- Short-circuit `||`: negated LHS condition is exposed as a path assumption on RHS VCs!
      let lVCs := collectExprVCs fuel' tm caller preconds env pathHyps l
      let rVCs := collectExprVCs fuel' tm caller preconds env (pathHyps ++ [.not (toH l)]) r
      lVCs ++ rVCs
    | .binary op l r _ _ sp =>
      let subVCs :=
        collectExprVCs fuel' tm caller preconds env pathHyps l
        ++ collectExprVCs fuel' tm caller preconds env pathHyps r
      let lH := toH l
      let rH := toH r
      let here : List RawVC :=
        match op with
        | .add => [mk "int_overflow" sp (HolTerm.inI64 (.add lH rH))]
        | .sub => [mk "int_overflow" sp (HolTerm.inI64 (.sub lH rH))]
        | .mul => [mk "int_overflow" sp (HolTerm.inI64 (.mul lH rH))]
        | .div | .mod =>
          [mk "div_by_zero" sp
            (.and (.neq rH (.intLit 0))
              (.not (.and (.eq lH (.intLit i64Min)) (.eq rH (.intLit (-1))))))]
        | .eq | .neq | .lt | .le | .gt | .ge | .and | .or | .pipe => []
      subVCs ++ here
    | .call callee args _ sp =>
      let argVCs := walkList args
      let argHs := args.map toH
      let callVCs : List RawVC :=
        match callee with
        | .builtinRef op _ _ _ =>
          match op, argHs with
          | .intQuot, [a, b] | .intRem, [a, b] =>
            [mk "div_by_zero" sp
              (.and (.neq b (.intLit 0))
                (.not (.and (.eq a (.intLit i64Min)) (.eq b (.intLit (-1))))))]
          | .byteAdd, [a, b] =>
            [mk "byte_overflow" sp (.le (.add a b) (.intLit 255))]
          | .byteSub, [a, b] =>
            [mk "byte_overflow" sp (.le b a)]
          | .floatAdd, [a, b] => [mk "float_finite" sp (.isFinite (.floatAdd a b))]
          | .floatSub, [a, b] => [mk "float_finite" sp (.isFinite (.floatSub a b))]
          | .floatMul, [a, b] => [mk "float_finite" sp (.isFinite (.floatMul a b))]
          | .floatDiv, [a, b] =>
            [mk "float_finite" sp (.and (.neq b (.floatLit "0.0" 0.0)) (.isFinite (.floatDiv a b)))]
          | .floatNeg, [a] => [mk "float_finite" sp (.isFinite (.floatNeg a))]
          | .floatAbs, [a] => [mk "float_finite" sp (.isFinite (.floatAbs a))]
          | .floatSqrt, [a] =>
            [mk "float_finite" sp (.and (.floatLe (.floatLit "0.0" 0.0) a) (.isFinite (.floatSqrt a)))]
          | .floatFromInt, [a] => [mk "float_finite" sp (.isFinite (.floatFromInt a))]
          | .arrayGet, [arr, idx] | .arraySet, [arr, idx, _] =>
            let ety := match holTermTy? 64 arr with | some (.array e) => e | _ => .int
            [mk "index_bounds" sp (.and (.le (.intLit 0) idx) (.lt idx (.arrLen ety arr)))]
          | .arraySwap, [arr, i, j] =>
            let ety := match holTermTy? 64 arr with | some (.array e) => e | _ => .int
            [mk "index_bounds" sp
              (.and (.and (.le (.intLit 0) i) (.lt i (.arrLen ety arr)))
                    (.and (.le (.intLit 0) j) (.lt j (.arrLen ety arr))))]
          | .arenaGet, [arn, idx] =>
            let ety := match holTermTy? 64 arn with | some (.arena e) => e | _ => .int
            [mk "index_bounds" sp (.and (.le (.intLit 0) idx) (.lt idx (.arnLen ety arn)))]
          | .stringByteAt, [str, idx] =>
            [mk "index_bounds" sp (.and (.le (.intLit 0) idx) (.lt idx (.strLen str)))]
          | _, _ => []
        | .topRef fnName _ _ _ =>
          let disp := findFnDisplay tm fnName
          -- 1. Emit call-site precondition VC if callee has a `requires` contract!
          let preVCs : List RawVC :=
            match preconds.find? (fun p => p.fnName == disp) with
            | none => []
            | some pc =>
              let bindings := (pc.params.map Prod.fst).zip argHs
              [mk s!"precondition_{disp}" sp (substMany bindings pc.prop)]
          -- 2. Emit `decreases` termination VC if caller & callee both carry `decreases` clauses!
          let decVCs : List RawVC :=
            match caller.decreases, tm.functions.find? (fun f => f.name == fnName) with
            | some callerDec, some calleeFn =>
              match calleeFn.decreases with
              | none => []
              | some calleeDec =>
                let mCurr := texprToHol 128 tm env callerDec
                let calleeParams :=
                  (List.range calleeFn.params.length).zip calleeFn.params |>.map fun (i, (p, pty)) =>
                    (patParamInfo tm.subst p pty i).1
                let calleeEnv := calleeParams.zip argHs
                let mCall := texprToHol 128 tm calleeEnv calleeDec
                [mk "decreases" sp
                  (.and (.le (.intLit 0) mCurr)
                    (.and (.le (.intLit 0) mCall) (.lt mCall mCurr)))]
            | _, _ => []
          preVCs ++ decVCs
        | other => collectExprVCs fuel' tm caller preconds env pathHyps other
      argVCs ++ callVCs
    | .letIn binds body _ _ =>
      let (bindVCs, env', hyps') :=
        binds.foldl
          (fun (acc : List RawVC × List (String × HolTerm) × List HolTerm) b =>
            let (vcs, curEnv, curHyps) := acc
            let rVCs := collectExprVCs fuel' tm caller preconds curEnv curHyps b.rhs
            let rH := texprToHol 128 tm curEnv b.rhs
            match b.pat with
            | .var vn _ _ => (vcs ++ rVCs, (vn, rH) :: curEnv, curHyps)
            | _ => (vcs ++ rVCs, curEnv, curHyps))
          ([], env, pathHyps)
      bindVCs ++ collectExprVCs fuel' tm caller preconds env' hyps' body
    | .caseGuards guards _ _ =>
      let (gVCs, _) :=
        guards.foldl
          (fun (acc : List RawVC × List HolTerm) g =>
            let (vcs, curHyps) := acc
            match g.cond with
            | none =>
              (vcs ++ collectExprVCs fuel' tm caller preconds env curHyps g.body, curHyps)
            | some c =>
              let cH := texprToHol 128 tm env c
              let cVCs := collectExprVCs fuel' tm caller preconds env curHyps c
              let bVCs := collectExprVCs fuel' tm caller preconds env (curHyps ++ [cH]) g.body
              (vcs ++ cVCs ++ bVCs, curHyps ++ [.not cH]))
          ([], pathHyps)
      gVCs
    | .caseOf scrut _ _ arms _ _ =>
      let scrutVCs := collectExprVCs fuel' tm caller preconds env pathHyps scrut
      let sH := toH scrut
      let (armVCs, _) :=
        arms.foldl
          (fun (acc : List RawVC × List HolTerm) (arm : TCaseArm) =>
            let (vcs, priorNegs) := acc
            let (matchHyps, nextNegs, armEnv) : List HolTerm × List HolTerm × List (String × HolTerm) :=
              match arm.pat with
              | .boolLit true _ => ([sH], priorNegs ++ [HolTerm.not sH], env)
              | .boolLit false _ => ([HolTerm.not sH], priorNegs ++ [sH], env)
              | .intLit n _ => ([HolTerm.eq sH (.intLit n)], priorNegs ++ [HolTerm.neq sH (.intLit n)], env)
              | .charLit c _ =>
                let cn := Int.ofNat c.toNat
                ([HolTerm.eq sH (.intLit cn)], priorNegs ++ [HolTerm.neq sH (.intLit cn)], env)
              | .var vn _ _ => ([], priorNegs, (vn, sH) :: env)
              | _ => ([], priorNegs, env)
            let curHyps := pathHyps ++ priorNegs ++ matchHyps
            let thisVCs :=
              match arm.body with
              | some b => collectExprVCs fuel' tm caller preconds armEnv curHyps b
              | none =>
                let (gv, _) :=
                  arm.guards.foldl
                    (fun (ga : List RawVC × List HolTerm) (g : TGuardBranch) =>
                      let (gvcs, gh) := ga
                      match g.cond with
                      | none =>
                        (gvcs ++ collectExprVCs fuel' tm caller preconds armEnv gh g.body, gh)
                      | some c =>
                        let cH := texprToHol 128 tm armEnv c
                        let cv := collectExprVCs fuel' tm caller preconds armEnv gh c
                        let bv := collectExprVCs fuel' tm caller preconds armEnv (gh ++ [cH]) g.body
                        (gvcs ++ cv ++ bv, gh ++ [HolTerm.not cH]))
                    ([], curHyps)
                gv
            (vcs ++ thisVCs, nextNegs))
          ([], [])
      scrutVCs ++ armVCs

/-- Export a typechecked `TModule` to `HolModuleExport` (`HolTheory` + automatic `ProofObligation`s).
    For Layer 1 (`core`), emits all trap-freedom, `decreases`, and call-site precondition VCs.
    For Layer 2 (`pure`), exports definitions cleanly with zero mandatory VCs. -/
def exportModuleToHol (tm : TModule) (preconds : List FnPrecond := []) : HolModuleExport :=
  let holAdts : List HolAdtDef :=
    tm.adts.map adtInfoToHol ++ tm.records.map recordInfoToHol
  let holDefs : List HolFnDef :=
    tm.functions.map fun f =>
      let hParams :=
        (List.range f.params.length).zip f.params |>.map fun (i, (p, pty)) =>
          patParamInfo tm.subst p pty i
      let hRet := inferTyToHol 64 tm.subst f.retTy
      let hBody := texprToHol 256 tm [] f.body
      { name := f.displayName, params := hParams, retTy := hRet, body := hBody }
  let obligations : List ProofObligation :=
    if tm.layer != .core then []
    else
      tm.functions.foldl (fun acc f =>
        let hParams :=
          (List.range f.params.length).zip f.params |>.map fun (i, (p, pty)) =>
            patParamInfo tm.subst p pty i
        -- Automatic primitive type invariants on function parameters (`inI64`, `isFinite`, `inByte`)
        let paramTypeHyps : List HolTerm :=
          hParams.filterMap fun (pn, pt) =>
            match pt with
            | .int => some (HolTerm.inI64 (.var pn .int))
            | .float => some (HolTerm.isFinite (.var pn .float))
            | .byte => some (HolTerm.inByte (.var pn .byte))
            | _ => none
        let preHyps : List HolTerm :=
          match preconds.find? (fun p => p.fnName == f.displayName) with
          | none => []
          | some pc =>
            let bindings := (pc.params.map Prod.fst).zip (hParams.map (fun (n, t) => .var n t))
            [substMany bindings pc.prop]
        let baseHyps := paramTypeHyps ++ preHyps
        let rawVCs := collectExprVCs 512 tm f preconds [] baseHyps f.body
        let numbered :=
          (List.range rawVCs.length).zip rawVCs |>.map fun (idx, rvc) =>
            let vcName := s!"{f.displayName}_{rvc.kind}_{idx + 1}"
            let closedGoal := HolTerm.mkForalls hParams (HolTerm.mkImps rvc.hyps rvc.prop)
            { name := vcName, fnName := f.displayName, kind := rvc.kind
            , span := rvc.span, goal := closedGoal : ProofObligation }
        acc ++ numbered) []
  { moduleName := tm.name
  , layer := tm.layer
  , theory := { adts := holAdts, defs := holDefs }
  , obligations := obligations
  }

/-- Pretty-print a `HolModuleExport` for inspection (`xylem export-hol`). -/
def HolModuleExport.render (exp : HolModuleExport) : String :=
  let header := s!"-- Exported HOL theory for `{exp.moduleName}` (layer: {exp.layer.name})"
  let defLines := exp.theory.defs.map fun d =>
    let ps := d.params.map (fun (n, t) => s!"({n} : {t.render})")
    s!"def {d.name} {String.intercalate " " ps} : {d.retTy.render} =\n  {d.body.render}"
  let vcLines := exp.obligations.map fun vc =>
    s!"obligation {vc.name} [{vc.kind}] :\n  {vc.goal.render}"
  String.intercalate "\n\n" (header :: defLines ++ vcLines) ++ "\n"

end Xylem.Core
