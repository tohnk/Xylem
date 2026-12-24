import Xylem.Core.HolExport

namespace Xylem.Core

/-!
Isar-Style Proof File Lexer, Parser, and LCF-Verified Proof Checker (`Xylem/Core/Isar.lean`,
SPEC.md Section 7).
- Pure, total, proof-friendly Lean 4 (zero `Id.run`, zero `let mut`, zero `partial`).
- Strictly respects the LCF kernel boundary: every discharged VC and every user `theorem`
  MUST produce a genuine `HolKernel.Thm` with `hyps == []` and matching `concl`.
- Supports:
  * `proof <ModuleName>`
  * `requires <fn> (<p1> : <T1>) ... : <Formula>`
  * `obligation <vcName> : by <tactic> | proof ... qed`
  * `discharge_all by <tactic>`
  * `theorem <name> : <Formula> (by <tactic> | proof ... qed)`
  * Structured Isar steps: `fix`, `assume`, `have`, `unfold`, `cases` (`case True =>`, `case False =>`),
    `induction` (`case Ctor (x : T) ... =>`), `show ... by/proof`.
  * Tactics: `arith`, `simp [f1, ...]`, `auto [f1, ...]`, `exact h`, `assumption`, `refl`.
-/

structure VerifyError where
  file : String
  line : Nat
  message : String
  deriving Repr, BEq

/-! ### 1. Lightweight Proof-File Lexer -/

private inductive ITokKind where
  | ident (s : String)
  | intLit (n : Int)
  | floatLit (raw : String) (val : Float)
  | strLit (s : String)
  | charLit (c : Char)
  | lParen | rParen | lBracket | rBracket
  | colon | dot | comma | arrow | fatArrow
  | eq | neq | lt | le | gt | ge
  | plus | minus | star | slash | percent
  | andOp | orOp | tilde
  | eof
  deriving Repr, BEq

private structure ITok where
  kind : ITokKind
  line : Nat
  deriving Repr

private def isIdStart (c : Char) : Bool :=
  ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || c == '_'

private def isIdCont (c : Char) : Bool :=
  isIdStart c || ('0' <= c && c <= '9') || c == '.'

private def isDig (c : Char) : Bool :=
  '0' <= c && c <= '9'

private def takeWhileChars (pred : Char -> Bool) (cs : List Char) (acc : List Char) :
    String × List Char :=
  match cs with
  | c :: rest => if pred c then takeWhileChars pred rest (c :: acc) else (String.ofList acc.reverse, cs)
  | [] => (String.ofList acc.reverse, [])

private def skipLineCmt : List Char -> List Char
  | [] => []
  | '\n' :: rest => '\n' :: rest
  | _ :: rest => skipLineCmt rest

private def skipBlockCmt (fuel : Nat) (depth : Nat) (line : Nat) : List Char -> Option (Nat × List Char)
  | [] => none
  | cs =>
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match cs with
      | '{' :: '-' :: rest => skipBlockCmt fuel' (depth + 1) line rest
      | '-' :: '}' :: rest =>
        if depth <= 1 then some (line, rest)
        else skipBlockCmt fuel' (depth - 1) line rest
      | '\n' :: rest => skipBlockCmt fuel' depth (line + 1) rest
      | _ :: rest => skipBlockCmt fuel' depth line rest
      | [] => none

private def takeStrLit (cs : List Char) (acc : List Char) : Option (String × List Char) :=
  match cs with
  | '"' :: rest => some (String.ofList acc.reverse, rest)
  | '\n' :: _ | '\r' :: _ => none
  | '\\' :: c :: rest =>
    match c with
    | 'n' => takeStrLit rest ('\n' :: acc)
    | 't' => takeStrLit rest ('\t' :: acc)
    | 'r' => takeStrLit rest ('\r' :: acc)
    | '0' => takeStrLit rest (Char.ofNat 0 :: acc)
    | '\\' => takeStrLit rest ('\\' :: acc)
    | '"' => takeStrLit rest ('"' :: acc)
    | '\'' => takeStrLit rest ('\'' :: acc)
    | _ => none
  | c :: rest => takeStrLit rest (c :: acc)
  | [] => none

private def parseSaturatedNat (cap : Nat) (s : String) : Nat :=
  s.toList.foldl (fun acc c =>
    if acc > cap then cap + 1 else acc * 10 + (c.toNat - '0'.toNat)) 0

private def buildFloatLit (intStr fracStr : String) (expSign : Int) (expStr : String) : Option Float :=
  let intVal := intStr.toNat?.getD 0
  let fracDigits := fracStr.toList.map (fun c => c.toNat - '0'.toNat)
  let (mantissa, fracLen) := fracDigits.foldl (fun (m, k) d => (m * 10 + d, k + 1)) (intVal, 0)
  if mantissa == 0 then
    some 0.0
  else
    let expCap := max 1000000 (intStr.length + fracLen + 1000)
    let expVal := if expStr.isEmpty then 0 else parseSaturatedNat expCap expStr
    let totalExp : Int := expSign * (Int.ofNat expVal) - (Int.ofNat fracLen)
    if totalExp > 400 then none
    else if totalExp + Int.ofNat (intStr.length + fracLen) < -400 then some 0.0
    else
      let f :=
        if totalExp >= 0 then Float.ofScientific mantissa false totalExp.toNat
        else Float.ofScientific mantissa true (-totalExp).toNat
      if f.isNaN || f.isInf then none else some f

private def lexIsar (src : String) : Except VerifyError (List ITok) :=
  let rec go (fuel : Nat) (line : Nat) (cs : List Char) (acc : List ITok) :
      Except VerifyError (List ITok) :=
    match fuel with
    | 0 => .error { file := "<proof>", line := line, message := "proof lexer fuel exhausted" }
    | fuel' + 1 =>
      match cs with
      | [] => .ok ((ITok.mk .eof line :: acc).reverse)
      | '\n' :: rest => go fuel' (line + 1) rest acc
      | ' ' :: rest | '\r' :: rest | '\t' :: rest => go fuel' line rest acc
      | '-' :: '-' :: rest => go fuel' line (skipLineCmt rest) acc
      | '{' :: '-' :: rest =>
        match skipBlockCmt (rest.length + 1) 1 line rest with
        | some (line', rest') => go fuel' line' rest' acc
        | none => .error { file := "<proof>", line := line, message := "unterminated block comment in proof" }
      | '-' :: '>' :: rest => go fuel' line rest (ITok.mk .arrow line :: acc)
      | '=' :: '>' :: rest => go fuel' line rest (ITok.mk .fatArrow line :: acc)
      | '/' :: '\\' :: rest => go fuel' line rest (ITok.mk .andOp line :: acc)
      | '\\' :: '/' :: rest => go fuel' line rest (ITok.mk .orOp line :: acc)
      | '!' :: '=' :: rest => go fuel' line rest (ITok.mk .neq line :: acc)
      | '<' :: '=' :: rest => go fuel' line rest (ITok.mk .le line :: acc)
      | '>' :: '=' :: rest => go fuel' line rest (ITok.mk .ge line :: acc)
      | '(' :: rest => go fuel' line rest (ITok.mk .lParen line :: acc)
      | ')' :: rest => go fuel' line rest (ITok.mk .rParen line :: acc)
      | '[' :: rest => go fuel' line rest (ITok.mk .lBracket line :: acc)
      | ']' :: rest => go fuel' line rest (ITok.mk .rBracket line :: acc)
      | ':' :: rest => go fuel' line rest (ITok.mk .colon line :: acc)
      | '.' :: rest => go fuel' line rest (ITok.mk .dot line :: acc)
      | ',' :: rest => go fuel' line rest (ITok.mk .comma line :: acc)
      | '=' :: rest => go fuel' line rest (ITok.mk .eq line :: acc)
      | '<' :: rest => go fuel' line rest (ITok.mk .lt line :: acc)
      | '>' :: rest => go fuel' line rest (ITok.mk .gt line :: acc)
      | '+' :: rest => go fuel' line rest (ITok.mk .plus line :: acc)
      | '-' :: rest => go fuel' line rest (ITok.mk .minus line :: acc)
      | '*' :: rest => go fuel' line rest (ITok.mk .star line :: acc)
      | '/' :: rest => go fuel' line rest (ITok.mk .slash line :: acc)
      | '%' :: rest => go fuel' line rest (ITok.mk .percent line :: acc)
      | '~' :: rest => go fuel' line rest (ITok.mk .tilde line :: acc)
      | '"' :: rest =>
        match takeStrLit rest [] with
        | some (s, r') => go fuel' line r' (ITok.mk (.strLit s) line :: acc)
        | none => .error { file := "<proof>", line := line, message := "unterminated string literal or unknown escape in proof" }
      | '\'' :: '\\' :: ec :: '\'' :: rest =>
        match ec with
        | 'n' => go fuel' line rest (ITok.mk (.charLit '\n') line :: acc)
        | 't' => go fuel' line rest (ITok.mk (.charLit '\t') line :: acc)
        | 'r' => go fuel' line rest (ITok.mk (.charLit '\r') line :: acc)
        | '0' => go fuel' line rest (ITok.mk (.charLit (Char.ofNat 0)) line :: acc)
        | '\\' => go fuel' line rest (ITok.mk (.charLit '\\') line :: acc)
        | '\'' => go fuel' line rest (ITok.mk (.charLit '\'') line :: acc)
        | '"' => go fuel' line rest (ITok.mk (.charLit '"') line :: acc)
        | other =>
          .error { file := "<proof>", line := line, message := s!"unknown character escape `\\{other}` in proof" }
      | '\'' :: c :: '\'' :: rest =>
        if c == '\n' || c == '\'' || c == '\\' then
          .error { file := "<proof>", line := line, message := "invalid char literal in proof" }
        else
          go fuel' line rest (ITok.mk (.charLit c) line :: acc)
      | '\'' :: _ =>
        .error { file := "<proof>", line := line, message := "unterminated or invalid char literal in proof" }
      | c :: rest =>
        if isDig c then
          let (numStr, r1) := takeWhileChars isDig (c :: rest) []
          let (hasDot, fracStr, r2) :=
            match r1 with
            | '.' :: d :: r' =>
              if isDig d then
                let (fs, r3) := takeWhileChars isDig (d :: r') []
                (true, fs, r3)
              else (false, "", r1)
            | _ => (false, "", r1)
          let hasTrailingIdent (rem : List Char) : Bool :=
            match rem with
            | nc :: _ => isIdStart nc || isDig nc
            | [] => false
          match r2 with
          | 'e' :: re | 'E' :: re =>
            if !hasDot then
              .error { file := "<proof>", line := line, message := "float literal with exponent requires a decimal fractional part in proof" }
            else
              let (expSign, signStr, rAfterSign) :=
                match re with
                | '+' :: r' => (1, "+", r')
                | '-' :: r' => (-1, "-", r')
                | _ => (1, "", re)
              match rAfterSign with
              | d :: r' =>
                if isDig d then
                  let (expStr, rFinal) := takeWhileChars isDig (d :: r') []
                  let raw := s!"{numStr}.{fracStr}e{signStr}{expStr}"
                  if hasTrailingIdent rFinal then
                    .error { file := "<proof>", line := line, message := s!"unexpected identifier character immediately following float literal `{raw}`" }
                  else
                    match buildFloatLit numStr fracStr expSign expStr with
                    | some fv => go fuel' line rFinal (ITok.mk (.floatLit raw fv) line :: acc)
                    | none => .error { file := "<proof>", line := line, message := s!"float literal `{raw}` is not finite" }
                else
                  .error { file := "<proof>", line := line, message := "expected exponent digits in float literal" }
              | [] => .error { file := "<proof>", line := line, message := "expected exponent digits in float literal" }
          | _ =>
            if hasDot then
              let raw := s!"{numStr}.{fracStr}"
              if hasTrailingIdent r2 then
                .error { file := "<proof>", line := line, message := s!"unexpected identifier character immediately following float literal `{raw}`" }
              else
                match buildFloatLit numStr fracStr 1 "" with
                | some fv => go fuel' line r2 (ITok.mk (.floatLit raw fv) line :: acc)
                | none => .error { file := "<proof>", line := line, message := s!"float literal `{raw}` is not finite" }
            else if hasTrailingIdent r1 then
              .error { file := "<proof>", line := line, message := s!"unexpected identifier character immediately following integer literal `{numStr}`" }
            else
              go fuel' line r1 (ITok.mk (.intLit (Int.ofNat (numStr.toNat?.getD 0))) line :: acc)
        else if isIdStart c then
          let (s, r1) := takeWhileChars isIdCont (c :: rest) []
          -- Strip trailing `.` (so `forall (x : Int). ...` keeps `.` separate!)
          if s.endsWith "." && s.length > 1 then
            let base := (s.dropEnd 1).toString
            go fuel' line ('.' :: r1) (ITok.mk (.ident base) line :: acc)
          else
            go fuel' line r1 (ITok.mk (.ident s) line :: acc)
        else
          .error { file := "<proof>", line := line, message := s!"unexpected character `{c}` in proof file" }
  let cs := src.toList
  go (cs.length * 2 + 16) 1 cs []

/-! ### 2. Isar Proof AST -/

inductive IsarTactic where
  | arith
  | refl
  | assumption
  | exact (name : String)
  | simp (unfolds : List String)
  | auto (unfolds : List String)
  deriving Repr

mutual
  inductive IsarProof where
    | byTactic (tac : IsarTactic) (line : Nat)
    | block (steps : List IsarStep) (line : Nat)
    deriving Repr

  inductive IsarStep where
    | fix (varName : String) (ty : HolTy) (line : Nat)
    | assume (hypName : String) (prop : HolTerm) (line : Nat)
    | haveStep (hypName : String) (prop : HolTerm) (proof : IsarProof) (line : Nat)
    | unfold (fnNames : List String) (line : Nat)
    | cases (cond : HolTerm) (onTrue : List IsarStep) (onFalse : List IsarStep) (line : Nat)
    | induction (varName : String) (branches : List (String × List (String × HolTy) × List IsarStep)) (line : Nat)
    | showStep (goal : HolTerm) (proof : IsarProof) (line : Nat)
    | finishBy (tac : IsarTactic) (line : Nat)
    deriving Repr
end

inductive IsarDecl where
  | requiresDecl (fnName : String) (params : List (String × HolTy)) (prop : HolTerm) (line : Nat)
  | obligationDecl (vcName : String) (proof : IsarProof) (line : Nat)
  | dischargeAllDecl (tac : IsarTactic) (line : Nat)
  | theoremDecl (name : String) (goal : HolTerm) (proof : IsarProof) (line : Nat)
  deriving Repr

structure IsarFile where
  moduleName : String
  decls : List IsarDecl
  deriving Repr

/-! ### 3. Isar Parser (pure recursive, uses `HolTheory` to resolve function/constructor types!) -/

private structure IPState where
  file : String
  toks : Array ITok
  pos : Nat

private def IPState.peek (st : IPState) : ITok :=
  match st.toks[st.pos]? with
  | some t => t
  | none => { kind := .eof, line := 1 }

private def IPState.advance (st : IPState) : IPState :=
  { st with pos := st.pos + 1 }

private def expectKind (k : ITokKind) (desc : String) (st : IPState) :
    Except VerifyError (ITok × IPState) :=
  let t := st.peek
  if t.kind == k then .ok (t, st.advance)
  else .error { file := st.file, line := t.line, message := s!"expected {desc}" }

private def expectIdent (desc : String) (st : IPState) : Except VerifyError (String × IPState) :=
  let t := st.peek
  match t.kind with
  | .ident s => .ok (s, st.advance)
  | _ => .error { file := st.file, line := t.line, message := s!"expected {desc}" }

private def expectKw (kw : String) (st : IPState) : Except VerifyError (Unit × IPState) :=
  let t := st.peek
  match t.kind with
  | .ident s =>
    if s == kw then .ok ((), st.advance)
    else .error { file := st.file, line := t.line, message := s!"expected `{kw}`, got `{s}`" }
  | _ => .error { file := st.file, line := t.line, message := s!"expected `{kw}`" }

private def peekKw (kw : String) (st : IPState) : Bool :=
  match st.peek.kind with
  | .ident s => s == kw
  | _ => false

private def isIsarKeyword (s : String) : Bool :=
  ["proof", "qed", "by", "fix", "assume", "have", "unfold", "cases", "case",
   "induction", "show", "theorem", "obligation", "requires", "discharge_all",
   "then", "else", "forall", "exists", "if"].contains s

private def parseHolTy (fuel : Nat) (st : IPState) : Except VerifyError (HolTy × IPState) :=
  match fuel with
  | 0 => .error { file := st.file, line := st.peek.line, message := "type parser fuel exhausted" }
  | fuel' + 1 =>
    let parseAtomTy (s : IPState) : Except VerifyError (HolTy × IPState) :=
      match s.peek.kind with
      | .lParen => do
        let (first, s1) <- parseHolTy fuel' s.advance
        if s1.peek.kind == .comma then
          let rec parseTupleTail (tf : Nat) (cur : IPState) (acc : List HolTy) :
              Except VerifyError (List HolTy × IPState) :=
            match tf with
            | 0 => .error { file := cur.file, line := cur.peek.line, message := "tuple type too large" }
            | tf' + 1 =>
              if cur.peek.kind == .comma then do
                let (nextTy, c1) <- parseHolTy fuel' cur.advance
                parseTupleTail tf' c1 (nextTy :: acc)
              else .ok (acc.reverse, cur)
          let (elems, s2) <- parseTupleTail 32 s1 [first]
          let (_, s3) <- expectKind .rParen "`)`" s2
          return (.tuple elems, s3)
        else
          let (_, s2) <- expectKind .rParen "`)`" s1
          return (first, s2)
      | .ident "Int" => .ok (.int, s.advance)
      | .ident "Bool" => .ok (.bool, s.advance)
      | .ident "Byte" => .ok (.byte, s.advance)
      | .ident "Float" => .ok (.float, s.advance)
      | .ident "Char" => .ok (.char, s.advance)
      | .ident "String" => .ok (.string, s.advance)
      | .ident "Unit" => .ok (.unit, s.advance)
      | .ident "Array" => do
        let (elem, s1) <- parseHolTy fuel' s.advance
        return (.array elem, s1)
      | .ident "Arena" => do
        let (elem, s1) <- parseHolTy fuel' s.advance
        return (.arena elem, s1)
      | .ident name =>
        if name.front.isUpper then
          -- Collect zero or more type arguments (parens, primitives, user ADTs, or lowercase type vars)
          let rec collectArgs (af : Nat) (cur : IPState) (acc : List HolTy) :
              Except VerifyError (List HolTy × IPState) :=
            match af with
            | 0 => .ok (acc.reverse, cur)
            | af' + 1 =>
              match cur.peek.kind with
              | .lParen => do
                let (first, c1) <- parseHolTy fuel' cur.advance
                if c1.peek.kind == .comma then
                  let rec parseTup (tf : Nat) (ts : IPState) (tacc : List HolTy) :
                      Except VerifyError (List HolTy × IPState) :=
                    match tf with
                    | 0 => .error { file := ts.file, line := ts.peek.line, message := "tuple type too large" }
                    | tf' + 1 =>
                      if ts.peek.kind == .comma then do
                        let (nt, ts1) <- parseHolTy fuel' ts.advance
                        parseTup tf' ts1 (nt :: tacc)
                      else .ok (tacc.reverse, ts)
                  let (es, c2) <- parseTup 32 c1 [first]
                  let (_, c3) <- expectKind .rParen "`)`" c2
                  collectArgs af' c3 (.tuple es :: acc)
                else
                  let (_, c2) <- expectKind .rParen "`)`" c1
                  collectArgs af' c2 (first :: acc)
              | .ident argN =>
                if isIsarKeyword argN then .ok (acc.reverse, cur)
                else
                  let aTy :=
                    match argN with
                    | "Int" => HolTy.int | "Bool" => .bool | "Byte" => .byte
                    | "Float" => .float | "String" => .string | "Char" => .char | "Unit" => .unit
                    | _ => if argN.front.isUpper then .adt argN [] else .tvar argN
                  collectArgs af' cur.advance (aTy :: acc)
              | _ => .ok (acc.reverse, cur)
          do
            let (args, s1) <- collectArgs 8 s.advance []
            return (.adt name args, s1)
        else
          .ok (.tvar name, s.advance)
      | _ => .error { file := s.file, line := s.peek.line, message := "expected HOL type" }
    do
      let (lhs, s1) <- parseAtomTy st
      if s1.peek.kind == .arrow then
        let (rhs, s2) <- parseHolTy fuel' s1.advance
        return (.arrow lhs rhs, s2)
      else
        return (lhs, s1)

private def parseBinders (fuel : Nat) (st : IPState) (acc : List (String × HolTy)) :
    Except VerifyError (List (String × HolTy) × IPState) :=
  match fuel with
  | 0 => .ok (acc.reverse, st)
  | fuel' + 1 =>
    if st.peek.kind == .lParen then do
      let (vn, s1) <- expectIdent "variable name" st.advance
      let (_, s2) <- expectKind .colon "`:`" s1
      let (vt, s3) <- parseHolTy 32 s2
      let (_, s4) <- expectKind .rParen "`)`" s3
      parseBinders fuel' s4 ((vn, vt) :: acc)
    else
      .ok (acc.reverse, st)

/-- Match a polymorphic constructor's field pattern type against an actual argument type,
    binding ADT `typeParams` consistently (`C3-S1-5`). -/
private def matchHolTyParam (fuel : Nat) (paramNames : List String) (pat actual : HolTy)
    (env : List (String × HolTy)) : Option (List (String × HolTy)) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match pat with
    | .tvar n =>
      if paramNames.contains n then
        match env.find? (fun (k, _) => k == n) with
        | some (_, prev) => if prev == actual then some env else none
        | none => some ((n, actual) :: env)
      else if pat == actual then some env else none
    | .array pe =>
      match actual with | .array ae => matchHolTyParam fuel' paramNames pe ae env | _ => none
    | .arena pe =>
      match actual with | .arena ae => matchHolTyParam fuel' paramNames pe ae env | _ => none
    | .tuple pes =>
      match actual with
      | .tuple aes =>
        if pes.length != aes.length then none
        else (pes.zip aes).foldlM (fun acc (p, a) => matchHolTyParam fuel' paramNames p a acc) env
      | _ => none
    | .adt pn pas =>
      match actual with
      | .adt an aas =>
        if pn != an || pas.length != aas.length then none
        else (pas.zip aas).foldlM (fun acc (p, a) => matchHolTyParam fuel' paramNames p a acc) env
      | _ => none
    | .arrow p1 p2 =>
      match actual with
      | .arrow a1 a2 => do
        let e1 <- matchHolTyParam fuel' paramNames p1 a1 env
        matchHolTyParam fuel' paramNames p2 a2 e1
      | _ => none
    | other => if other == actual then some env else none

private def inferCtorAdtArgs (adt : HolAdtDef) (cdef : HolCtorDef) (cargs : List HolTerm) :
    Option (List HolTy) := do
  if cargs.length != cdef.fieldTys.length then none
  else if adt.typeParams.isEmpty then some []
  else do
    let argTys <- cargs.mapM (holTermTy? 1024)
    let env <- (cdef.fieldTys.zip argTys).foldlM
      (fun acc (pt, aty) => matchHolTyParam 64 adt.typeParams pt aty acc) []
    adt.typeParams.mapM (fun tp => (env.find? (fun (k, _) => k == tp)).map Prod.snd)

private def lookupCtorInTheory (thy : HolTheory) (cname : String) : Option (HolAdtDef × HolCtorDef) :=
  thy.adts.findSome? fun a =>
    match a.ctors.find? (fun c => c.name == cname) with
    | some c => some (a, c)
    | none => none

private def isTermStart (st : IPState) : Bool :=
  match st.peek.kind with
  | .intLit _ | .floatLit _ _ | .strLit _ | .charLit _ | .lParen => true
  | .ident s =>
    !(["proof", "qed", "by", "fix", "assume", "have", "unfold", "cases", "case",
       "induction", "show", "theorem", "obligation", "requires", "discharge_all",
       "then", "else"].contains s)
  | _ => false

/-- Parse a `HolTerm` expression using `thy` and active typed variable environment `varEnv`. -/
private def parseHolTerm (fuel : Nat) (thy : HolTheory) (varEnv : List (String × HolTy))
    (st : IPState) : Except VerifyError (HolTerm × IPState) :=
  match fuel with
  | 0 => .error { file := st.file, line := st.peek.line, message := "formula parser fuel exhausted" }
  | fuel' + 1 =>
    if peekKw "forall" st then do
      let (bs, s1) <- parseBinders 16 st.advance []
      if bs.isEmpty then
        .error { file := st.file, line := st.peek.line, message := "expected `(x : T)` binder after `forall`" }
      else do
        let (_, s2) <- expectKind .dot "`.`" s1
        let (body, s3) <- parseHolTerm fuel' thy (bs.reverse ++ varEnv) s2
        return (HolTerm.mkForalls bs body, s3)
    else if peekKw "exists" st then do
      let (bs, s1) <- parseBinders 16 st.advance []
      if bs.isEmpty then
        .error { file := st.file, line := st.peek.line, message := "expected `(x : T)` binder after `exists`" }
      else do
        let (_, s2) <- expectKind .dot "`.`" s1
        let (body, s3) <- parseHolTerm fuel' thy (bs.reverse ++ varEnv) s2
        return (bs.foldr (fun (n, t) acc => .exists n t acc) body, s3)
    else if peekKw "if" st then do
      let (c, s1) <- parseHolTerm fuel' thy varEnv st.advance
      let (_, s2) <- expectKw "then" s1
      let (t1, s3) <- parseHolTerm fuel' thy varEnv s2
      let (_, s4) <- expectKw "else" s3
      let (t2, s5) <- parseHolTerm fuel' thy varEnv s4
      return (.ite c t1 t2, s5)
    else
      -- Precedence ladder: imp -> or -> and -> not -> cmp -> add -> mul -> neg -> app -> atom
      let parseAtom (s : IPState) : Except VerifyError (HolTerm × IPState) :=
        match s.peek.kind with
        | .intLit n => .ok (.intLit n, s.advance)
        | .floatLit raw fv => .ok (.floatLit raw fv, s.advance)
        | .strLit str => .ok (.strLit str, s.advance)
        | .charLit ch => .ok (.charLit ch, s.advance)
        | .lParen => do
          let (e, s1) <- parseHolTerm fuel' thy varEnv s.advance
          let (_, s2) <- expectKind .rParen "`)`" s1
          return (e, s2)
        | .ident "True" => .ok (.boolLit true, s.advance)
        | .ident "False" => .ok (.boolLit false, s.advance)
        | .ident name =>
          -- Resolve lexical binders, user definitions, and ADT constructors BEFORE built-ins & `i64Min`/`i64Max` (`C3-S1-3`)!
          match varEnv.find? (fun (k, _) => k == name) with
          | some (_, ty) => .ok (.var name ty, s.advance)
          | none =>
            match thy.findDef name with
            | some d =>
              let fnTy := d.params.foldr (fun (_, pt) acc => .arrow pt acc) d.retTy
              .ok (.const name fnTy, s.advance)
            | none =>
              match lookupCtorInTheory thy name with
              | some (adt, cdef) =>
                if cdef.fieldTys.isEmpty then
                  if adt.typeParams.isEmpty then
                    .ok (.ctorApp adt.name cdef.name [] (.adt adt.name []), s.advance)
                  else
                    .error { file := s.file, line := s.peek.line
                           , message := s!"nullary polymorphic constructor `{name}` requires concrete type arguments" }
                else
                  let cTy := cdef.fieldTys.foldr (fun pt acc => .arrow pt acc) (.adt adt.name (adt.typeParams.map .tvar))
                  .ok (.const name cTy, s.advance)
              | none =>
                if name == "i64Min" then .ok (.intLit i64Min, s.advance)
                else if name == "i64Max" then .ok (.intLit i64Max, s.advance)
                else
                  -- Built-in HOL predicate/function heads (explicit allowlist — reject unknown identifiers!)
                  let builtinHeads :=
                    ["inI64", "inByte", "isFinite", "Float.isFinite",
                     "Int.quot", "Int.rem", "Int.compare", "Bool.compare", "Unit.compare",
                     "Byte.toInt", "Byte.fromInt", "Byte.add", "Byte.sub", "Byte.compare",
                     "Char.fromInt", "Char.toInt", "Char.compare",
                     "Float.le", "Float.lt", "Float.gt", "Float.ge", "Float.compare",
                     "Float.add", "Float.sub", "Float.mul", "Float.div",
                     "Float.neg", "Float.abs", "Float.sqrt", "Float.fromInt",
                     "String.length", "String.byteAt", "String.append", "String.fromInt",
                     "String.compare", "String.fromUtf8",
                     "Array.length", "Array.get", "Array.set", "Array.push", "Array.swap", "Array.append",
                     "Arena.new", "Arena.alloc", "Arena.get", "Arena.len"]
                  if builtinHeads.contains name then
                    .ok (.const name (.tvar "_builtin"), s.advance)
                  else
                    .error { file := s.file, line := s.peek.line, message := s!"unknown identifier `{name}`" }
        | _ => .error { file := s.file, line := s.peek.line, message := "expected HOL term" }

      let parseApp (s : IPState) : Except VerifyError (HolTerm × IPState) := do
        let (head, s1) <- parseAtom s
        let rec loopApp (af : Nat) (curS : IPState) (argsAcc : List HolTerm) :
            Except VerifyError (List HolTerm × IPState) :=
          match af with
          | 0 => .ok (argsAcc.reverse, curS)
          | af' + 1 =>
            if isTermStart curS then do
              let (a, nextS) <- parseAtom curS
              loopApp af' nextS (a :: argsAcc)
            else .ok (argsAcc.reverse, curS)
        let (args, s2) <- loopApp 16 s1 []
        match head, args with
        | .const name (.tvar "_builtin"), [] =>
          .error { file := s.file, line := s.peek.line, message := s!"built-in HOL operator `{name}` requires arguments" }
        | _, [] => return (head, s2)
        | .const "inI64" (.tvar "_builtin"), [a] => return (HolTerm.inI64 a, s2)
        | .const "inByte" (.tvar "_builtin"), [a] => return (HolTerm.inByte a, s2)
        | .const "Byte.toInt" (.tvar "_builtin"), [a] => return (HolTerm.byteToInt a, s2)
        | .const "isFinite" (.tvar "_builtin"), [a] | .const "Float.isFinite" (.tvar "_builtin"), [a] => return (HolTerm.isFinite a, s2)
        | .const "Float.le" (.tvar "_builtin"), [a, b] => return (HolTerm.floatLe a b, s2)
        | .const "Float.lt" (.tvar "_builtin"), [a, b] => return (HolTerm.floatLt a b, s2)
        | .const "Float.gt" (.tvar "_builtin"), [a, b] => return (HolTerm.floatLt b a, s2)
        | .const "Float.ge" (.tvar "_builtin"), [a, b] => return (HolTerm.floatLe b a, s2)
        | .const "Float.add" (.tvar "_builtin"), [a, b] => return (HolTerm.floatAdd a b, s2)
        | .const "Float.sub" (.tvar "_builtin"), [a, b] => return (HolTerm.floatSub a b, s2)
        | .const "Float.mul" (.tvar "_builtin"), [a, b] => return (HolTerm.floatMul a b, s2)
        | .const "Float.div" (.tvar "_builtin"), [a, b] => return (HolTerm.floatDiv a b, s2)
        | .const "Float.neg" (.tvar "_builtin"), [a] => return (HolTerm.floatNeg a, s2)
        | .const "Float.abs" (.tvar "_builtin"), [a] => return (HolTerm.floatAbs a, s2)
        | .const "Float.sqrt" (.tvar "_builtin"), [a] => return (HolTerm.floatSqrt a, s2)
        | .const "Float.fromInt" (.tvar "_builtin"), [a] => return (HolTerm.floatFromInt a, s2)
        | .const "Int.quot" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "Int.quot" (.arrow .int (.arrow .int .int))) a) b, s2)
        | .const "Int.rem" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "Int.rem" (.arrow .int (.arrow .int .int))) a) b, s2)
        | .const "Int.compare" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "Int.compare" (.arrow .int (.arrow .int (.adt "Ordering" [])))) a) b, s2)
        | .const "Bool.compare" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "Bool.compare" (.arrow .bool (.arrow .bool (.adt "Ordering" [])))) a) b, s2)
        | .const "Unit.compare" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "Unit.compare" (.arrow .unit (.arrow .unit (.adt "Ordering" [])))) a) b, s2)
        | .const "Byte.add" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "Byte.add" (.arrow .byte (.arrow .byte .byte))) a) b, s2)
        | .const "Byte.sub" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "Byte.sub" (.arrow .byte (.arrow .byte .byte))) a) b, s2)
        | .const "Byte.fromInt" (.tvar "_builtin"), [a] =>
          return (.app (.const "Byte.fromInt" (.arrow .int (.adt "Maybe" [.byte]))) a, s2)
        | .const "Byte.compare" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "Byte.compare" (.arrow .byte (.arrow .byte (.adt "Ordering" [])))) a) b, s2)
        | .const "Char.fromInt" (.tvar "_builtin"), [a] =>
          return (.app (.const "Char.fromInt" (.arrow .int (.adt "Maybe" [.char]))) a, s2)
        | .const "Char.toInt" (.tvar "_builtin"), [a] =>
          return (.app (.const "Char.toInt" (.arrow .char .int)) a, s2)
        | .const "Char.compare" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "Char.compare" (.arrow .char (.arrow .char (.adt "Ordering" [])))) a) b, s2)
        | .const "Float.compare" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "Float.compare" (.arrow .float (.arrow .float (.adt "Ordering" [])))) a) b, s2)
        | .const "String.length" (.tvar "_builtin"), [a] => return (HolTerm.strLen a, s2)
        | .const "String.byteAt" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "String.byteAt" (.arrow .string (.arrow .int .byte))) a) b, s2)
        | .const "String.append" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "String.append" (.arrow .string (.arrow .string .string))) a) b, s2)
        | .const "String.fromInt" (.tvar "_builtin"), [a] =>
          return (.app (.const "String.fromInt" (.arrow .int .string)) a, s2)
        | .const "String.compare" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "String.compare" (.arrow .string (.arrow .string (.adt "Ordering" [])))) a) b, s2)
        | .const "String.fromUtf8" (.tvar "_builtin"), [a] =>
          return (.app (.const "String.fromUtf8" (.arrow (.array .byte) (.adt "Result" [.int, .string]))) a, s2)
        | .const "Array.length" (.tvar "_builtin"), [a] =>
          match holTermTy? 1024 a with
          | some (.array ety) => return (HolTerm.arrLen ety a, s2)
          | _ => .error { file := s.file, line := s.peek.line, message := "`Array.length` expects an Array argument" }
        | .const "Array.get" (.tvar "_builtin"), [a, i] =>
          match holTermTy? 1024 a with
          | some (.array ety) => return (.app (.app (.const "Array.get" (.arrow (.array ety) (.arrow .int ety))) a) i, s2)
          | _ => .error { file := s.file, line := s.peek.line, message := "`Array.get` expects an Array argument" }
        | .const "Array.set" (.tvar "_builtin"), [a, i, v] =>
          match holTermTy? 1024 a with
          | some (.array ety) =>
            return (.app (.app (.app (.const "Array.set" (.arrow (.array ety) (.arrow .int (.arrow ety (.array ety))))) a) i) v, s2)
          | _ => .error { file := s.file, line := s.peek.line, message := "`Array.set` expects an Array argument" }
        | .const "Array.push" (.tvar "_builtin"), [a, v] =>
          match holTermTy? 1024 a with
          | some (.array ety) =>
            return (.app (.app (.const "Array.push" (.arrow (.array ety) (.arrow ety (.array ety)))) a) v, s2)
          | _ => .error { file := s.file, line := s.peek.line, message := "`Array.push` expects an Array argument" }
        | .const "Array.swap" (.tvar "_builtin"), [a, i, j] =>
          match holTermTy? 1024 a with
          | some (.array ety) =>
            return (.app (.app (.app (.const "Array.swap" (.arrow (.array ety) (.arrow .int (.arrow .int (.array ety))))) a) i) j, s2)
          | _ => .error { file := s.file, line := s.peek.line, message := "`Array.swap` expects an Array argument" }
        | .const "Array.append" (.tvar "_builtin"), [a, b] =>
          match holTermTy? 1024 a with
          | some (.array ety) =>
            return (.app (.app (.const "Array.append" (.arrow (.array ety) (.arrow (.array ety) (.array ety)))) a) b, s2)
          | _ => .error { file := s.file, line := s.peek.line, message := "`Array.append` expects an Array argument" }
        | .const "Arena.len" (.tvar "_builtin"), [a] =>
          match holTermTy? 1024 a with
          | some (.arena ety) => return (HolTerm.arnLen ety a, s2)
          | _ => .error { file := s.file, line := s.peek.line, message := "`Arena.len` expects an Arena argument" }
        | .const "Arena.get" (.tvar "_builtin"), [a, i] =>
          match holTermTy? 1024 a with
          | some (.arena ety) => return (.app (.app (.const "Arena.get" (.arrow (.arena ety) (.arrow .int ety))) a) i, s2)
          | _ => .error { file := s.file, line := s.peek.line, message := "`Arena.get` expects an Arena argument" }
        | .const "Arena.alloc" (.tvar "_builtin"), [a, v] =>
          match holTermTy? 1024 a with
          | some (.arena ety) =>
            return (.app (.app (.const "Arena.alloc" (.arrow (.arena ety) (.arrow ety (.tuple [.arena ety, .int])))) a) v, s2)
          | _ => .error { file := s.file, line := s.peek.line, message := "`Arena.alloc` expects an Arena argument" }
        | .const name (.tvar "_builtin"), _ =>
          .error { file := s.file, line := s.peek.line, message := s!"wrong arity for built-in HOL operator `{name}`" }
        | .const cname _, cargs =>
          match lookupCtorInTheory thy cname with
          | some (adt, cdef) =>
            if cargs.length != cdef.fieldTys.length then
              .error { file := s.file, line := s.peek.line
                     , message := s!"constructor `{cname}` expects {cdef.fieldTys.length} argument(s), got {cargs.length}" }
            else
              match inferCtorAdtArgs adt cdef cargs with
              | some adtArgs => return (.ctorApp adt.name cname cargs (.adt adt.name adtArgs), s2)
              | none =>
                .error { file := s.file, line := s.peek.line
                       , message := s!"cannot infer polymorphic type arguments for constructor `{cname}`" }
          | none => return (HolTerm.mkAppChain head cargs, s2)
        | _, _ => return (HolTerm.mkAppChain head args, s2)

      let parseUnary (s : IPState) : Except VerifyError (HolTerm × IPState) :=
        if s.peek.kind == .minus then do
          let (a, s1) <- parseApp s.advance
          match a with
          | .intLit n => return (.intLit (-n), s1)
          | .floatLit raw fv => return (.floatLit s!"-{raw}" (-fv), s1)
          | _ => return (.neg a, s1)
        else parseApp s

      let parseMul (s : IPState) : Except VerifyError (HolTerm × IPState) := do
        let (lhs, s1) <- parseUnary s
        let rec loopMul (mf : Nat) (acc : HolTerm) (cs : IPState) :
            Except VerifyError (HolTerm × IPState) :=
          match mf with
          | 0 => .ok (acc, cs)
          | mf' + 1 =>
            match cs.peek.kind with
            | .star => do let (r, s2) <- parseUnary cs.advance; loopMul mf' (.mul acc r) s2
            | .slash => do let (r, s2) <- parseUnary cs.advance; loopMul mf' (.ediv acc r) s2
            | .percent => do let (r, s2) <- parseUnary cs.advance; loopMul mf' (.emod acc r) s2
            | _ => .ok (acc, cs)
        loopMul 32 lhs s1

      let parseAdd (s : IPState) : Except VerifyError (HolTerm × IPState) := do
        let (lhs, s1) <- parseMul s
        let rec loopAdd (af : Nat) (acc : HolTerm) (cs : IPState) :
            Except VerifyError (HolTerm × IPState) :=
          match af with
          | 0 => .ok (acc, cs)
          | af' + 1 =>
            match cs.peek.kind with
            | .plus => do let (r, s2) <- parseMul cs.advance; loopAdd af' (.add acc r) s2
            | .minus => do let (r, s2) <- parseMul cs.advance; loopAdd af' (.sub acc r) s2
            | _ => .ok (acc, cs)
        loopAdd 32 lhs s1

      let parseCmp (s : IPState) : Except VerifyError (HolTerm × IPState) := do
        let (lhs, s1) <- parseAdd s
        match s1.peek.kind with
        | .eq => do let (r, s2) <- parseAdd s1.advance; return (.eq lhs r, s2)
        | .neq => do let (r, s2) <- parseAdd s1.advance; return (.neq lhs r, s2)
        | .lt => do let (r, s2) <- parseAdd s1.advance; return (.lt lhs r, s2)
        | .le => do let (r, s2) <- parseAdd s1.advance; return (.le lhs r, s2)
        | .gt => do let (r, s2) <- parseAdd s1.advance; return (.gt lhs r, s2)
        | .ge => do let (r, s2) <- parseAdd s1.advance; return (.ge lhs r, s2)
        | _ => return (lhs, s1)

      let rec parseNot (nf : Nat) (s : IPState) : Except VerifyError (HolTerm × IPState) :=
        match nf with
        | 0 => parseCmp s
        | nf' + 1 =>
          if s.peek.kind == .tilde then do
            let (p, s1) <- parseNot nf' s.advance
            return (.not p, s1)
          else parseCmp s

      let rec parseAnd (af : Nat) (s : IPState) : Except VerifyError (HolTerm × IPState) :=
        match af with
        | 0 => parseNot 16 s
        | af' + 1 => do
          let (l, s1) <- parseNot 16 s
          if s1.peek.kind == .andOp then do
            let (r, s2) <- parseAnd af' s1.advance
            return (.and l r, s2)
          else return (l, s1)

      let rec parseOr (of_ : Nat) (s : IPState) : Except VerifyError (HolTerm × IPState) :=
        match of_ with
        | 0 => parseAnd 32 s
        | of' + 1 => do
          let (l, s1) <- parseAnd 32 s
          if s1.peek.kind == .orOp then do
            let (r, s2) <- parseOr of' s1.advance
            return (.or l r, s2)
          else return (l, s1)

      do
        let (l, s1) <- parseOr 32 st
        if s1.peek.kind == .arrow then do
          let (r, s2) <- parseHolTerm fuel' thy varEnv s1.advance
          return (.imp l r, s2)
        else return (l, s1)

private def parseBracketIdents (st : IPState) : Except VerifyError (List String × IPState) :=
  if st.peek.kind != .lBracket then .ok ([], st)
  else
    let rec go (f : Nat) (s : IPState) (acc : List String) :
        Except VerifyError (List String × IPState) :=
      match f with
      | 0 => .error { file := s.file, line := s.peek.line, message := "unclosed `[`" }
      | f' + 1 =>
        if s.peek.kind == .rBracket then .ok (acc.reverse, s.advance)
        else do
          let (id, s1) <- expectIdent "definition name" s
          let s2 := if s1.peek.kind == .comma then s1.advance else s1
          go f' s2 (id :: acc)
    go 32 st.advance []

private def parseTactic (st : IPState) : Except VerifyError (IsarTactic × IPState) :=
  let t := st.peek
  match t.kind with
  | .ident "arith" => .ok (.arith, st.advance)
  | .ident "refl" => .ok (.refl, st.advance)
  | .ident "assumption" => .ok (.assumption, st.advance)
  | .ident "exact" => do
    let (n, s1) <- expectIdent "hypothesis/theorem name after `exact`" st.advance
    return (.exact n, s1)
  | .ident "simp" => do
    let (ns, s1) <- parseBracketIdents st.advance
    return (.simp ns, s1)
  | .ident "auto" => do
    let (ns, s1) <- parseBracketIdents st.advance
    return (.auto ns, s1)
  | _ => .error { file := st.file, line := t.line, message := "expected tactic (`arith`, `simp`, `auto`, `exact`, `assumption`, `refl`)" }

mutual
  private def parseIsarProof (fuel : Nat) (thy : HolTheory) (varEnv : List (String × HolTy))
      (st : IPState) : Except VerifyError (IsarProof × IPState) :=
    match fuel with
    | 0 => .error { file := st.file, line := st.peek.line, message := "proof parser fuel exhausted" }
    | fuel' + 1 =>
      let ln := st.peek.line
      if peekKw "by" st then do
        let (tac, s1) <- parseTactic st.advance
        return (.byTactic tac ln, s1)
      else if peekKw "proof" st then do
        let (steps, s1) <- parseIsarSteps fuel' thy varEnv st.advance []
        let (_, s2) <- expectKw "qed" s1
        return (.block steps ln, s2)
      else
        .error { file := st.file, line := ln, message := "expected `by <tactic>` or `proof ... qed`" }

  private def parseIsarSteps (fuel : Nat) (thy : HolTheory) (varEnv : List (String × HolTy))
      (st : IPState) (acc : List IsarStep) : Except VerifyError (List IsarStep × IPState) :=
    match fuel with
    | 0 => .error { file := st.file, line := st.peek.line, message := "step parser fuel exhausted" }
    | fuel' + 1 =>
      let ln := st.peek.line
      if peekKw "qed" st || peekKw "case" st || st.peek.kind == .eof then
        .ok (acc.reverse, st)
      else if peekKw "fix" st then do
        let (vn, s1) <- expectIdent "variable name after `fix`" st.advance
        let (_, s2) <- expectKind .colon "`:`" s1
        let (vt, s3) <- parseHolTy 32 s2
        parseIsarSteps fuel' thy ((vn, vt) :: varEnv) s3 (.fix vn vt ln :: acc)
      else if peekKw "assume" st then do
        let (hn, s1) <- expectIdent "hypothesis name after `assume`" st.advance
        let (_, s2) <- expectKind .colon "`:`" s1
        let (prop, s3) <- parseHolTerm 64 thy varEnv s2
        parseIsarSteps fuel' thy varEnv s3 (.assume hn prop ln :: acc)
      else if peekKw "have" st then do
        let (hn, s1) <- expectIdent "lemma name after `have`" st.advance
        let (_, s2) <- expectKind .colon "`:`" s1
        let (prop, s3) <- parseHolTerm 64 thy varEnv s2
        let (pr, s4) <- parseIsarProof fuel' thy varEnv s3
        parseIsarSteps fuel' thy varEnv s4 (.haveStep hn prop pr ln :: acc)
      else if peekKw "unfold" st then do
        let rec readNames (nf : Nat) (cur : IPState) (ns : List String) :
            Except VerifyError (List String × IPState) :=
          match nf with
          | 0 => .ok (ns.reverse, cur)
          | nf' + 1 =>
            match cur.peek.kind with
            | .ident s =>
              if ["fix", "assume", "have", "unfold", "cases", "case", "induction", "show", "by", "qed"].contains s then
                .ok (ns.reverse, cur)
              else
                let next := if cur.advance.peek.kind == .comma then cur.advance.advance else cur.advance
                readNames nf' next (s :: ns)
            | _ => .ok (ns.reverse, cur)
        let (ns, s1) <- readNames 16 st.advance []
        parseIsarSteps fuel' thy varEnv s1 (.unfold ns ln :: acc)
      else if peekKw "cases" st then do
        let (cond, s1) <- parseHolTerm 64 thy varEnv st.advance
        let (_, s2) <- expectKw "case" s1
        let (_, s3) <- expectKw "True" s2
        let (_, s4) <- expectKind .fatArrow "`=>`" s3
        let (onT, s5) <- parseIsarSteps fuel' thy varEnv s4 []
        let (_, s6) <- expectKw "case" s5
        let (_, s7) <- expectKw "False" s6
        let (_, s8) <- expectKind .fatArrow "`=>`" s7
        let (onF, s9) <- parseIsarSteps fuel' thy varEnv s8 []
        parseIsarSteps fuel' thy varEnv s9 (.cases cond onT onF ln :: acc)
      else if peekKw "induction" st then do
        let (vn, s1) <- expectIdent "variable name after `induction`" st.advance
        let rec readBranches (bf : Nat) (cur : IPState)
            (bAcc : List (String × List (String × HolTy) × List IsarStep)) :
            Except VerifyError (List (String × List (String × HolTy) × List IsarStep) × IPState) :=
          match bf with
          | 0 => .ok (bAcc.reverse, cur)
          | bf' + 1 =>
            if !peekKw "case" cur then .ok (bAcc.reverse, cur)
            else do
              let (cname, c1) <- expectIdent "constructor name after `case`" cur.advance
              let (cParams, c2) <- parseBinders 16 c1 []
              let (_, c3) <- expectKind .fatArrow "`=>`" c2
              let (bSteps, c4) <- parseIsarSteps fuel' thy (cParams.reverse ++ varEnv) c3 []
              readBranches bf' c4 ((cname, cParams, bSteps) :: bAcc)
        let (brs, s2) <- readBranches 32 s1 []
        parseIsarSteps fuel' thy varEnv s2 (.induction vn brs ln :: acc)
      else if peekKw "show" st then do
        let (g, s1) <- parseHolTerm 64 thy varEnv st.advance
        let (pr, s2) <- parseIsarProof fuel' thy varEnv s1
        parseIsarSteps fuel' thy varEnv s2 (.showStep g pr ln :: acc)
      else if peekKw "by" st then do
        let (tac, s1) <- parseTactic st.advance
        parseIsarSteps fuel' thy varEnv s1 (.finishBy tac ln :: acc)
      else
        .error { file := st.file, line := ln, message := "unexpected token inside Isar `proof ... qed` block" }
end

private def parseIsarDecls (fuel : Nat) (thy : HolTheory) (st : IPState) (acc : List IsarDecl) :
    Except VerifyError (List IsarDecl × IPState) :=
  match fuel with
  | 0 => .error { file := st.file, line := st.peek.line, message := "declaration parser fuel exhausted" }
  | fuel' + 1 =>
    let ln := st.peek.line
    if st.peek.kind == .eof then .ok (acc.reverse, st)
    else if peekKw "requires" st then do
      let (fnName, s1) <- expectIdent "function name after `requires`" st.advance
      let (params, s2) <- parseBinders 16 s1 []
      let (_, s3) <- expectKind .colon "`:`" s2
      let (prop, s4) <- parseHolTerm 64 thy params.reverse s3
      parseIsarDecls fuel' thy s4 (.requiresDecl fnName params prop ln :: acc)
    else if peekKw "obligation" st then do
      let (vcName, s1) <- expectIdent "obligation name" st.advance
      let (_, s2) <- expectKind .colon "`:`" s1
      let (pr, s3) <- parseIsarProof 64 thy [] s2
      parseIsarDecls fuel' thy s3 (.obligationDecl vcName pr ln :: acc)
    else if peekKw "discharge_all" st then do
      let (_, s1) <- expectKw "by" st.advance
      let (tac, s2) <- parseTactic s1
      parseIsarDecls fuel' thy s2 (.dischargeAllDecl tac ln :: acc)
    else if peekKw "theorem" st then do
      let (tname, s1) <- expectIdent "theorem name" st.advance
      let (_, s2) <- expectKind .colon "`:`" s1
      let (goal, s3) <- parseHolTerm 64 thy [] s2
      let (pr, s4) <- parseIsarProof 64 thy [] s3
      parseIsarDecls fuel' thy s4 (.theoremDecl tname goal pr ln :: acc)
    else
      .error { file := st.file, line := ln, message := "expected `requires`, `obligation`, `discharge_all`, or `theorem`" }

def parseIsarFile (file : String) (thy : HolTheory) (src : String) :
    Except VerifyError IsarFile := do
  let toks <- lexIsar src
  let st0 : IPState := { file := file, toks := toks.toArray, pos := 0 }
  let (_, st1) <- expectKw "proof" st0
  let (modName, st2) <- expectIdent "module name after `proof`" st1
  let (decls, _) <- parseIsarDecls 256 thy st2 []
  return { moduleName := modName, decls := decls }

/-! ### 4. LCF-Verified Isar Proof Executor -/

private def runTactic (file : String) (line : Nat) (thy : HolTheory)
    (namedHyps : List (String × HolTerm)) (provedThms : List (String × Thm))
    (tac : IsarTactic) (goal : HolTerm) : Except VerifyError Thm :=
  let liftK {α : Type} (r : Except String α) : Except VerifyError α :=
    match r with | .ok a => .ok a | .error m => .error { file := file, line := line, message := m }
  let hyps := namedHyps.map Prod.snd
  match tac with
  | .refl =>
    match goal with
    | .eq l r =>
      if alphaEq 1024 l r then liftK (Thm.refl l)
      else .error { file := file, line := line, message := s!"`refl` failed: `{l.render}` ≠ `{r.render}`" }
    | _ => .error { file := file, line := line, message := s!"`refl` expects an equality goal, got `{goal.render}`" }
  | .assumption =>
    match hyps.find? (fun h => alphaEq 1024 h goal) with
    | some h => liftK (Thm.assume h)
    | none => .error { file := file, line := line, message := s!"`assumption` failed: goal `{goal.render}` not in hypotheses" }
  | .exact name =>
    match namedHyps.find? (fun (k, _) => k == name) with
    | some (_, h) =>
      if alphaEq 1024 h goal then liftK (Thm.assume h)
      else .error { file := file, line := line, message := s!"`exact {name}` failed: hypothesis `{h.render}` does not match `{goal.render}`" }
    | none =>
      match provedThms.find? (fun (k, _) => k == name) with
      | some (_, th) =>
        if alphaEq 1024 th.concl goal then .ok th
        else .error { file := file, line := line, message := s!"`exact {name}` failed: theorem `{th.concl.render}` does not match `{goal.render}`" }
      | none => .error { file := file, line := line, message := s!"unknown hypothesis or theorem `{name}`" }
  | .arith => liftK (tacticArith hyps goal)
  | .simp unfolds => liftK (tacticSimp thy unfolds hyps goal)
  | .auto unfolds => liftK (tacticAuto thy unfolds hyps goal)

mutual
  private def checkIsarProof (fuel : Nat) (file : String) (thy : HolTheory)
      (namedHyps : List (String × HolTerm)) (provedThms : List (String × Thm))
      (pr : IsarProof) (goal : HolTerm) : Except VerifyError Thm :=
    match fuel with
    | 0 => .error { file := file, line := 1, message := "Isar proof execution depth exceeded" }
    | fuel' + 1 =>
      match pr with
      | .byTactic tac ln => runTactic file ln thy namedHyps provedThms tac goal
      | .block steps ln => checkIsarSteps fuel' file ln thy namedHyps provedThms steps goal

  private def checkIsarSteps (fuel : Nat) (file : String) (blockLine : Nat) (thy : HolTheory)
      (namedHyps : List (String × HolTerm)) (provedThms : List (String × Thm))
      (steps : List IsarStep) (goal : HolTerm) : Except VerifyError Thm :=
    let liftK {α : Type} (ln : Nat) (r : Except String α) : Except VerifyError α :=
      match r with | .ok a => .ok a | .error m => .error { file := file, line := ln, message := m }
    match fuel with
    | 0 => .error { file := file, line := blockLine, message := "Isar step depth exceeded" }
    | fuel' + 1 =>
      match steps with
      | [] => .error { file := file, line := blockLine, message := s!"incomplete proof block: remaining goal `{goal.render}`" }
      | step :: rest =>
        match step with
        | .fix vName vTy ln =>
          match goal with
          | .forall origV origTy body =>
            if origTy != vTy then
              .error { file := file, line := ln, message := s!"`fix {vName} : {vTy.render}` does not match expected type `{origTy.render}`" }
            else do
              let instBody <-
                if origV == vName then .ok body
                else do
                  let bfvs <- liftK ln (freeVarNamesChecked 1024 body)
                  if bfvs.contains vName then
                    .error { file := file, line := ln, message := s!"`fix {vName}` clashes with existing free variable `{vName}` in goal" }
                  else liftK ln (substTermChecked 1024 origV (.var vName vTy) body)
              let thBody <- checkIsarSteps fuel' file ln thy namedHyps provedThms rest instBody
              liftK ln (Thm.forallIntro vName vTy thBody)
          | _ => .error { file := file, line := ln, message := s!"`fix {vName}` expects a `forall` goal, got `{goal.render}`" }
        | .assume hName prop ln =>
          match goal with
          | .imp ant con =>
            if !alphaEq 1024 ant prop then
              .error { file := file, line := ln, message := s!"`assume {hName}` formula `{prop.render}` does not match implication antecedent `{ant.render}`" }
            else do
              let thCon <- checkIsarSteps fuel' file ln thy (namedHyps ++ [(hName, ant)]) provedThms rest con
              liftK ln (Thm.impIntro ant thCon)
          | _ => .error { file := file, line := ln, message := s!"`assume {hName}` expects an implication goal, got `{goal.render}`" }
        | .haveStep hName prop subProof ln => do
          let thHave <- checkIsarProof fuel' file thy namedHyps provedThms subProof prop
          let thRest <- checkIsarSteps fuel' file ln thy (namedHyps ++ [(hName, prop)]) provedThms rest goal
          let thImp <- liftK ln (Thm.impIntro prop thRest)
          liftK ln (Thm.mp thImp thHave)
        | .unfold fnNames ln => do
          let (g1, thUnf) <- liftK ln (unfoldTermWithProof 32 thy fnNames goal)
          let (g2, thRed) <- liftK ln (reduceTermWithProof 32 thy g1)
          let thFwd <- liftK ln (Thm.trans thUnf thRed)
          let thBack <- liftK ln (Thm.sym thFwd)
          let thRest <- checkIsarSteps fuel' file ln thy namedHyps provedThms rest g2
          let thRaw <- liftK ln (Thm.eqMp thBack thRest)
          liftK ln (dischargeExtraHyps (namedHyps.map Prod.snd) thRaw)
        | .cases cond onT onF ln =>
          if !rest.isEmpty then
            .error { file := file, line := ln, message := "unreachable steps after terminal `cases`" }
          else do
            let thT <- checkIsarSteps fuel' file ln thy (namedHyps ++ [("_caseT", cond)]) provedThms onT goal
            let thF <- checkIsarSteps fuel' file ln thy (namedHyps ++ [("_caseF", .not cond)]) provedThms onF goal
            liftK ln (Thm.byCases cond thT thF)
        | .induction vName branches ln =>
          if !rest.isEmpty then
            .error { file := file, line := ln, message := "unreachable steps after terminal `induction`" }
          else
            match goal with
            | .forall origV (.adt adtName adtArgs) body => do
              let adtTy := HolTy.adt adtName adtArgs
              let body' <-
                if origV == vName then .ok body
                else do
                  let bfvs <- liftK ln (freeVarNamesChecked 1024 body)
                  if bfvs.contains vName then
                    .error { file := file, line := ln, message := s!"`induction {vName}` clashes with existing free variable `{vName}` in goal" }
                  else liftK ln (substTermChecked 1024 origV (.var vName adtTy) body)
              let outerHyps := namedHyps.map Prod.snd
              let provedBranches <-
                branches.foldlM
                  (fun (acc : List (String × List (String × HolTy) × Thm)) br => do
                    let (cname, cParams, bSteps) := br
                    let ctorTerm := HolTerm.ctorApp adtName cname (cParams.map (fun (n, t) => .var n t)) adtTy
                    let branchGoal <- liftK ln (substTermChecked 1024 vName ctorTerm body')
                    let indHyps <- cParams.foldlM (fun iAcc (pn, pt) =>
                      if pt == adtTy then do
                        let ih <- liftK ln (substTermChecked 1024 vName (.var pn pt) body')
                        .ok (iAcc ++ [(s!"ih_{pn}", ih)])
                      else .ok iAcc) []
                    let thBr <- checkIsarSteps fuel' file ln thy (namedHyps ++ indHyps) provedThms bSteps branchGoal
                    pure (acc ++ [(cname, cParams, thBr)]))
                  []
              liftK ln (Thm.adtInduction thy adtName adtArgs vName body' outerHyps provedBranches)
            | _ =>
              .error { file := file, line := ln, message := s!"`induction {vName}` expects a `forall ({vName} : <ADT>). ...` goal, got `{goal.render}`" }
        | .showStep target pr ln =>
          if !alphaEq 1024 target goal then
            .error { file := file, line := ln, message := s!"`show` goal `{target.render}` does not match active goal `{goal.render}`" }
          else if !rest.isEmpty then
            .error { file := file, line := ln, message := "unexpected steps after `show`" }
          else
            checkIsarProof fuel' file thy namedHyps provedThms pr goal
        | .finishBy tac ln =>
          if !rest.isEmpty then
            .error { file := file, line := ln, message := "unexpected steps after terminal `by`" }
          else
            runTactic file ln thy namedHyps provedThms tac goal
end

structure VerifiedModuleReport where
  moduleName : String
  layer : Layer
  obligationsTotal : Nat
  obligationsProved : Nat
  theoremsProved : List (String × Thm)
  deriving Repr

/-- End-to-end Layer 1 (`core`) / optional Layer 2 (`pure`) formal verification:
    parses the sibling `.hol` Isar proof file, extracts `requires` preconditions, exports the
    module to HOL + generates all automatic trap-freedom / termination / precondition VCs,
    and checks every obligation & user theorem through the opaque LCF HOL kernel! -/
def verifyModuleWithProof (tm : TModule) (proofFile : String) (proofSrc : String) :
    Except VerifyError VerifiedModuleReport := do
  -- First pass: export theory (without preconditions yet) so parser knows all types/functions/ctors.
  let baseExport <-
    match exportModuleToHol tm [] with
    | .ok exp => .ok exp
    | .error msg => .error { file := tm.file, line := 1, message := msg }
  let isar <- parseIsarFile proofFile baseExport.theory proofSrc
  if isar.moduleName != tm.name then
    throw { file := proofFile, line := 1
          , message := s!"proof module header `{isar.moduleName}` does not match Xylem module `{tm.name}`" }

  -- Collect and validate all `requires` preconditions against `baseExport.theory.defs`.
  let preconds <-
    isar.decls.foldlM (fun (acc : List FnPrecond) d =>
      match d with
      | .requiresDecl fnName params prop ln =>
        if tm.layer != .core then
          .error { file := proofFile, line := ln
                 , message := "`requires` preconditions are only supported on Layer 1 `core` modules (where caller precondition VCs are enforced)" }
        else if fnName == "main" then
          .error { file := proofFile, line := ln, message := "entry point `main` cannot carry an unproved `requires` precondition" }
        else if acc.any (fun p => p.fnName == fnName) then
          .error { file := proofFile, line := ln, message := s!"duplicate `requires` declaration for function `{fnName}`" }
        else
          match baseExport.theory.findDef fnName with
          | none =>
            .error { file := proofFile, line := ln, message := s!"`requires` refers to unknown function `{fnName}`" }
          | some fnDef =>
            let paramNames := params.map Prod.fst
            let hasDup := paramNames.foldl (fun (st : Bool × List String) x =>
              let (dup, seen) := st
              if seen.contains x then (true, seen) else (dup, x :: seen)) (false, []) |>.1
            if hasDup then
              .error { file := proofFile, line := ln
                     , message := s!"`requires {fnName}` has duplicate parameter names" }
            else if params.length != fnDef.params.length then
              .error { file := proofFile, line := ln
                     , message := s!"`requires {fnName}` has {params.length} parameter(s), expected {fnDef.params.length}" }
            else if !(params.zip fnDef.params).all (fun ((_, t1), (_, t2)) => t1 == t2) then
              .error { file := proofFile, line := ln
                     , message := s!"`requires {fnName}` parameter types do not match `{fnName}`'s signature" }
            else if holTermTy? 1024 prop != some .bool then
              .error { file := proofFile, line := ln
                     , message := s!"`requires {fnName}` precondition must have type Bool" }
            else
              match freeVarNamesChecked 1024 prop with
              | .error msg => .error { file := proofFile, line := ln, message := msg }
              | .ok fvs =>
                match fvs.find? (fun v => !paramNames.contains v) with
                | some badV =>
                  .error { file := proofFile, line := ln
                         , message := s!"`requires {fnName}` contains unbound variable `{badV}`" }
                | none =>
                  .ok (acc ++ [{ fnName := fnName, params := params, prop := prop }])
      | _ => .ok acc) []

  -- Second pass: export with validated preconditions to produce ALL VCs (trap + decreases + call-site preconds).
  let fullExport <-
    match exportModuleToHol tm preconds with
    | .ok exp => .ok exp
    | .error msg => .error { file := tm.file, line := 1, message := msg }
  let thy := fullExport.theory
  -- Soundness guard (`REG1-1`): collect all constant references inside a `HolTerm`
  -- (fail-closed on fuel exhaustion: returns all `thy.defs` names so nothing unverified can unfold!).
  let allDefNames : List String := thy.defs.map (·.name)
  let rec termConstRefs (fuel : Nat) (t : HolTerm) : List String :=
    match fuel with
    | 0 => allDefNames
    | fuel' + 1 =>
      match t with
      | .const n _ => [n]
      | .app f a => termConstRefs fuel' f ++ termConstRefs fuel' a
      | .lam _ _ b | .forall _ _ b | .exists _ _ b | .not b | .neg b => termConstRefs fuel' b
      | .eq l r | .and l r | .or l r | .imp l r
      | .add l r | .sub l r | .mul l r | .ediv l r | .emod l r
      | .lt l r | .le l r =>
        termConstRefs fuel' l ++ termConstRefs fuel' r
      | .ite c t1 t2 => termConstRefs fuel' c ++ termConstRefs fuel' t1 ++ termConstRefs fuel' t2
      | .ctorApp _ _ es _ =>
        es.foldl (fun acc e => acc ++ termConstRefs fuel' e) []
      | .matchCtor s _ brs _ =>
        brs.foldl (fun acc (_, _, b) => acc ++ termConstRefs fuel' b) (termConstRefs fuel' s)
      | .var _ _ | .intLit _ | .boolLit _ | .charLit _ | .strLit _ | .floatLit _ _ => []
  let defRefMap : List (String × List String) :=
    thy.defs.map fun d => (d.name, termConstRefs 1024 d.body)
  let partialDefNames : List String :=
    tm.functions.filterMap fun f => if f.isPartial then some f.displayName else none
  -- Strip EVERY `partial` function, EVERY function with an undischarged `"decreases"` VC,
  -- and EVERY function whose body transitively calls one of them, from `thy` for ALL
  -- `obligation`, `discharge_all`, and `theorem` steps until its entire SCC's termination
  -- obligations have been discharged!
  let thyAt (doneVCs : List (String × Thm)) : HolTheory :=
    let pendingDecFns : List String :=
      fullExport.obligations.filterMap fun vc =>
        if vc.kind == "decreases" && !(doneVCs.any (fun (n, _) => n == vc.name)) then
          some vc.fnName
        else none
    let initTainted := partialDefNames ++ pendingDecFns
    let rec closeTaint (steps : Nat) (tainted : List String) : List String :=
      match steps with
      | 0 => tainted
      | s' + 1 =>
        let newlyTainted := defRefMap.filterMap fun (dn, refs) =>
          if !tainted.contains dn && refs.any (tainted.contains ·) then some dn else none
        if newlyTainted.isEmpty then tainted
        else closeTaint s' (newlyTainted ++ tainted)
    let tainted := closeTaint (thy.defs.length + 1) initTainted
    { thy with defs := thy.defs.filter (fun d => !tainted.contains d.name) }

  -- Execute all explicit `obligation`, `discharge_all`, and `theorem` proofs through the LCF kernel!
  let (dischargedVCs, provedThms) <-
    isar.decls.foldlM
      (fun (state : List (String × Thm) × List (String × Thm)) d =>
        let (doneVCs, doneThms) := state
        match d with
        | .requiresDecl _ _ _ _ => .ok state
        | .obligationDecl vcName pr ln =>
          if doneVCs.any (fun (n, _) => n == vcName) then
            .error { file := proofFile, line := ln, message := s!"duplicate `obligation` proof for `{vcName}`" }
          else
            match fullExport.obligations.find? (fun vc => vc.name == vcName) with
            | none =>
              .error { file := proofFile, line := ln, message := s!"unknown obligation `{vcName}` in module `{tm.name}`" }
            | some vc => do
              let th <- checkIsarProof 128 proofFile (thyAt doneVCs) [] doneThms pr vc.goal
              if !th.hyps.isEmpty || !alphaEq 1024 th.concl vc.goal then
                .error { file := proofFile, line := ln, message := s!"obligation `{vcName}` proof did not discharge exact goal" }
              else
                .ok (doneVCs ++ [(vcName, th)], doneThms ++ [(vcName, th)])
        | .dischargeAllDecl tac ln =>
          -- Discharge `decreases` obligations FIRST so terminating functions unlock cleanly for subsequent VCs!
          let orderedVCs :=
            fullExport.obligations.filter (fun vc => vc.kind == "decreases")
            ++ fullExport.obligations.filter (fun vc => vc.kind != "decreases")
          orderedVCs.foldlM
            (fun (stInner : List (String × Thm) × List (String × Thm)) vc =>
              let (dVCs, dThms) := stInner
              if dVCs.any (fun (n, _) => n == vc.name) then .ok stInner
              else do
                let th <-
                  match runTactic proofFile ln (thyAt dVCs) [] dThms tac vc.goal with
                  | .ok t => .ok t
                  | .error e =>
                    .error { file := proofFile, line := ln
                           , message := s!"failed to discharge `{vc.name}` [{vc.kind}] at {tm.file}:{vc.span.startPos.line}:{vc.span.startPos.col}: {e.message}" }
                if !th.hyps.isEmpty || !alphaEq 1024 th.concl vc.goal then
                  .error { file := proofFile, line := ln, message := s!"internal LCF check failed for `{vc.name}`" }
                else
                  .ok (dVCs ++ [(vc.name, th)], dThms ++ [(vc.name, th)]))
            state
        | .theoremDecl tname goal pr ln =>
          if doneThms.any (fun (n, _) => n == tname) then
            .error { file := proofFile, line := ln, message := s!"duplicate `theorem` name `{tname}`" }
          else do
            let th <- checkIsarProof 128 proofFile (thyAt doneVCs) [] doneThms pr goal
            if !th.hyps.isEmpty || !alphaEq 1024 th.concl goal then
              .error { file := proofFile, line := ln, message := s!"theorem `{tname}` proof did not discharge exact goal" }
            else
              .ok (doneVCs, doneThms ++ [(tname, th)]))
      ([], [])

  -- Enforce completeness for Layer 1 (`core`): EVERY generated VC MUST be discharged!
  if tm.layer == .core then
    match fullExport.obligations.find? (fun vc => !(dischargedVCs.any (fun (n, _) => n == vc.name))) with
    | some missing =>
      throw { file := proofFile, line := 1
            , message := s!"undischarged Layer 1 `core` proof obligation `{missing.name}` [{missing.kind}] at {tm.file}:{missing.span.startPos.line}:{missing.span.startPos.col}:\n  {missing.goal.render}" }
    | none => pure ()

  return {
    moduleName := tm.name
    layer := tm.layer
    obligationsTotal := fullExport.obligations.length
    obligationsProved := dischargedVCs.length
    theoremsProved := provedThms
  }

end Xylem.Core
