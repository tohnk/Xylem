import Xylem.Core.HolExport
import Xylem.Core.HolSteps

namespace Xylem.Core

/-!
Isar-Style Proof File Lexer, Parser, and LCF-Verified Proof Checker (`Xylem/Core/Isar.lean`,
SPEC.md Section 7).
- Pure, total, proof-friendly Lean 4 (zero `Id.run`, zero `let mut`, zero `partial`).
- Strictly respects the LCF kernel boundary: every discharged VC and every user `theorem`
  MUST produce a genuine `HolKernel.Thm` with `hyps == []` and matching `concl`.
- Supports:
  * `proof <ModuleName>`
  * `invariant <fn>.<loop> : <Formula>` (implicit state and capture binders)
  * `requires <fn> (<p1> : <T1>) ... : <Formula>`
  * `obligation <vcName> : by <tactic> | proof ... qed`
  * `discharge_all by <tactic>`
  * `theorem <name> : <Formula> (by <tactic> | proof ... qed)`
  * Structured Isar steps: `fix`, `assume`, `have`, `unfold`, `rewrite`, `obtain`,
    `cases` (`case True =>`, `case False =>`), `cases_or` (`case Left =>`, `case Right =>`),
    `induction` (`case Ctor (x : T) ... =>`), `induct_int` (`induct_int n >= base with ih =>`),
    `show ... by/proof`.
  * Tactics: `arith`, `simp [f1, ...]`, `auto [f1, ...]`, `rewrite [h1, ...]`,
    `grind [f1, ...]`, `blast [f1, ...]`, `exact h`, `assumption`, `refl`, `hammer` (offline synthesis).
-/

structure VerifyError where
  file : String
  line : Nat
  message : String
  column : Nat := 1
  deriving Repr, BEq

def VerifyError.render (e : VerifyError) : String :=
  s!"{e.file}:{e.line}:{e.column}: error: {e.message}"

/-! ### 1. Lightweight Proof-File Lexer -/

private inductive ITokKind where
  | ident (s : String)
  | intLit (n : Int)
  | floatLit (raw : String) (val : Float)
  | fixedLit (n : Int) (ty : HolTy) -- `5i32`
  | float32Lit (val : Float) -- `1.5f32`, already rounded
  | strLit (s : String)
  | charLit (c : Char)
  | lParen | rParen | lBracket | rBracket
  | colon | dot | comma | arrow | fatArrow | pipe
  | eq | neq | lt | le | gt | ge
  | plus | minus | star | slash | percent
  | andOp | orOp | tilde
  | eof
  deriving Repr, BEq

private structure ITok where
  withOffset ::
  kind : ITokKind
  line : Nat
  -- Character offset for the tokens that delimit hammer edits.
  editStart : Nat := 0
  deriving Repr

private def ITok.mk (kind : ITokKind) (line : Nat) : ITok := { kind, line }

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

/-- The type a number literal names, as in `5i32`, and what follows it. -/
private def literalSuffix? (rest : List Char) : Option (HolTy × List Char) :=
  let found? :=
    match rest with
    | 'i' :: '3' :: '2' :: r => some (HolTy.adt "Int32" [], r)
    | 'u' :: '8' :: r => some (HolTy.byte, r)
    | 'u' :: '3' :: '2' :: r => some (HolTy.adt "UInt32" [], r)
    | 'u' :: '6' :: '4' :: r => some (HolTy.adt "UInt64" [], r)
    | 'f' :: '3' :: '2' :: r => some (holFloat32, r)
    | _ => none
  found?.filter fun (_, r) => !(r.head?.any fun c => isIdCont c && c != '.')

/-- `-n` or `n` as a literal of the fixed-width type `ty`. -/
private def fixedLiteral (file : String) (line : Nat) (n : Int) (ty : HolTy) : Except VerifyError HolTerm :=
  match holFixedInt? ty with
  | some f =>
    if f.lo <= n && n <= f.hi then .ok (.fixedOfInt f ty (.intLit n))
    else .error { file := file, line := line, message := s!"`{n}` does not fit in `{ty.render}`" }
  | none => .error { file := file, line := line, message := s!"`{n}` does not fit in `{ty.render}`" }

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
  -- Normal builds and replay don't need edit offsets for every `by` token.
  let trackEdits := src.contains "hammer"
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
      | '|' :: rest => go fuel' line rest (ITok.mk .pipe line :: acc)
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
          let float32Suffix? (rem : List Char) := (literalSuffix? rem).filter fun (ty, _) => ty == holFloat32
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
                  if let some (_, rest) := float32Suffix? rFinal then
                    match buildFloatLit numStr fracStr expSign expStr with
                    | some fv => go fuel' line rest (ITok.mk (.float32Lit fv.toFloat32.toFloat) line :: acc)
                    | none => .error { file := "<proof>", line := line, message := s!"float literal `{raw}` is not finite" }
                  else if hasTrailingIdent rFinal then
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
              if let some (_, rest) := float32Suffix? r2 then
                match buildFloatLit numStr fracStr 1 "" with
                | some fv => go fuel' line rest (ITok.mk (.float32Lit fv.toFloat32.toFloat) line :: acc)
                | none => .error { file := "<proof>", line := line, message := s!"float literal `{raw}` is not finite" }
              else if hasTrailingIdent r2 then
                .error { file := "<proof>", line := line, message := s!"unexpected identifier character immediately following float literal `{raw}`" }
              else
                match buildFloatLit numStr fracStr 1 "" with
                | some fv => go fuel' line r2 (ITok.mk (.floatLit raw fv) line :: acc)
                | none => .error { file := "<proof>", line := line, message := s!"float literal `{raw}` is not finite" }
            else if let some (ty, rest) := literalSuffix? r1 then
              let n := numStr.toNat?.getD 0
              let kind := if ty == holFloat32 then .float32Lit (Float.ofNat n).toFloat32.toFloat else .fixedLit (Int.ofNat n) ty
              go fuel' line rest (ITok.mk kind line :: acc)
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
            let editStart := if trackEdits && (s == "hammer" || s == "by" || s == "discharge_all") then
                src.length - r1.length - s.length else 0
            go fuel' line r1 ({ kind := .ident s, line, editStart } :: acc)
        else
          .error { file := "<proof>", line := line, message := s!"unexpected character `{c}` in proof file" }
  let cs := src.toList
  go (cs.length * 2 + 16) 1 cs []

/-- Imported facts have qualified names. Ordinary Isar looks them up by the
    literal identifier supplied to a tactic, `obtain` or `cases_or`. Include
    *all* dotted identifiers, even unsuccessful lookups; comments and string
    literals are not identifiers. On a lexer error keep everything and let
    the normal checker report the first error in the usual order. -/
def proofReferences (src : Option String) : Option (List String) :=
  match src with
  | none => some []
  | some s => (lexIsar s).toOption.map fun tokens => tokens.filterMap fun t =>
    match t.kind with
    | .ident n => if n.contains '.' then some n else none
    | _ => none

/-! ### 2. Isar Proof AST -/

inductive IsarTactic where
  | arith
  | refl
  | assumption
  | exact (name : String)
  | simp (names : List String)
  | auto (names : List String)
  | rewrite (names : List String)
  | grind (names : List String)
  | blast (names : List String)
  | hammer (start stop : Nat)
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
    | rewriteStep (names : List String) (line : Nat)
    | obtainStep (varName : String) (ty : HolTy) (hypName : String) (prop : HolTerm) (fromName : String) (line : Nat)
    | cases (cond : HolTerm) (onTrue : List IsarStep) (onFalse : List IsarStep) (line : Nat)
    | casesOrStep (hypName : String) (leftName : String) (leftSteps : List IsarStep)
        (rightName : String) (rightSteps : List IsarStep) (line : Nat)
    | induction (varName : String) (branches : List (String × List (String × HolTy) × List IsarStep)) (line : Nat)
    | intInductionStep (varName : String) (base : HolTerm) (ihName : String) (bodySteps : List IsarStep) (line : Nat)
    | showStep (goal : HolTerm) (proof : IsarProof) (line : Nat)
    | finishBy (tac : IsarTactic) (line : Nat) (beforeCase : Bool)
    deriving Repr
end

inductive IsarDecl where
  | requiresDecl (fnName : String) (params : List (String × HolTy)) (prop : HolTerm) (line : Nat) (trapOnly : Bool)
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
  types : List String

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
  ["proof", "qed", "by", "fix", "assume", "have", "unfold", "rewrite", "obtain",
   "cases", "cases_or", "case", "induction", "induct_int", "show", "theorem",
   "obligation", "requires", "traps_unless", "invariant", "discharge_all", "otherwise", "forall", "exists", "if"].contains s

/-- Resolve a unique short name in this module's type scope. An explicit
    qualification is never discarded. No upstream constructor is added. -/
private def resolveHolType (st : IPState) (name : String) : String :=
  if name.contains '.' then name else
  match st.types.filter (fun n => holTypeLabel n == name) with
  | [qualified] => qualified
  | _ => name

private def proofStart (file : String) (thy : HolTheory) (tokens : List ITok) : IPState :=
  { file, toks := tokens.toArray, pos := 0, types := thy.adts.map (·.name) ++ thy.opaqueTypes }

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
      | .ident "Box" => parseHolTy fuel' s.advance -- same value erasure as `inferTyToHol`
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
                    | _ =>
                      let norm := resolveHolType cur argN
                      if norm.front.isUpper then .adt norm [] else .tvar argN
                  collectArgs af' cur.advance (aTy :: acc)
              | _ => .ok (acc.reverse, cur)
          do
            let (args, s1) <- collectArgs 8 s.advance []
            return (.adt (resolveHolType s name) args, s1)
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

/-- Lower `.hol` record dot-projection chains `r.f1.f2` into the exact single-constructor
    `.matchCtor` representation emitted by `HolExport.lean` (zero new kernel primitives). -/
private def projectRecordFields (thy : HolTheory) (file : String) (line : Nat)
    (baseTerm : HolTerm) (fields : List String) : Except VerifyError HolTerm :=
  fields.foldlM (fun curTerm fname => do
    match holTermTy? 1024 curTerm with
    | some (.adt adtName adtArgs) =>
      match thy.findAdt adtName with
      | some adt =>
        match adt.ctors with
        | [cdef] =>
          if adt.recordFields.length != cdef.fieldTys.length then
            .error { file := file, line := line, message := s!"`{adtName}` is not a record with named fields (cannot project `.{fname}`)" }
          else if adtArgs.length != adt.typeParams.length then
            .error { file := file, line := line, message := s!"record `{adtName}` type-argument arity mismatch projecting `.{fname}`" }
          else
            match adt.recordFields.findIdx? (· == fname) with
            | none =>
              .error { file := file, line := line, message := s!"record `{adtName}` has no field `{fname}`" }
            | some fidx =>
              let tyEnv := adt.typeParams.zip adtArgs
              let instFieldTys <-
                match cdef.fieldTys.mapM (substHolTyChecked 64 tyEnv) with
                | .ok ts => .ok ts
                | .error m => .error { file := file, line := line, message := m }
              match instFieldTys[fidx]? with
              | none => .error { file := file, line := line, message := s!"field index out of range for `{adtName}.{fname}`" }
              | some targetTy =>
                let used :=
                  match freeVarNamesChecked 512 curTerm with
                  | .ok vs => vs
                  | .error _ => []
                let (binders, _) :=
                  ((List.range instFieldTys.length).zip instFieldTys).foldl
                    (fun (acc : List (String × HolTy) × List String) (idx, fty) =>
                      let (bs, u) := acc
                      let bn := freshAvoid s!"_rf{idx}" u
                      (bs ++ [(bn, fty)], bn :: u))
                    ([], used)
                match binders[fidx]? with
                | some (targetVar, _) =>
                  .ok (.matchCtor curTerm adt.name [(cdef.name, binders, .var targetVar targetTy)] targetTy)
                | none => .error { file := file, line := line, message := s!"internal field binder error for `{adtName}.{fname}`" }
        | _ => .error { file := file, line := line, message := s!"type `{adtName}` is not a record (cannot project `.{fname}`)" }
      | none => .error { file := file, line := line, message := s!"unknown record type `{adtName}` projecting `.{fname}`" }
    | some otherTy =>
      .error { file := file, line := line, message := s!"cannot project field `.{fname}` on non-record type `{otherTy.render}`" }
    | none =>
      .error { file := file, line := line, message := s!"cannot infer type of target when projecting `.{fname}`" }) baseTerm

private def isTermStart (st : IPState) : Bool :=
  match st.peek.kind with
  | .intLit _ | .floatLit _ _ | .fixedLit _ _ | .float32Lit _ | .strLit _ | .charLit _ | .lParen => true
  | .ident s =>
    !(["proof", "qed", "by", "fix", "assume", "have", "unfold", "rewrite", "obtain",
       "cases", "cases_or", "case", "induction", "induct_int", "show", "theorem",
       "obligation", "requires", "traps_unless", "invariant", "discharge_all", "otherwise", "from", "with"].contains s)
  | _ => false

/-- A mention of a generic function, at the types of the arguments it is given. Type variables that only
    occur in the result stay as they are. -/
def instantiateHeadTypes (thy : HolTheory) (head : HolTerm) (args : List HolTerm) : HolTerm :=
  let fit (n : String) (ty : HolTy) (allArgs : List HolTerm) : HolTy :=
    match thy.findDef n with
    | none => ty
    | some d =>
      let env? := (d.params.zip allArgs).foldlM (fun env ((_, pty), a) =>
        (holTermTy? 1024 a).bind (matchHolTy 64 env pty)) []
      match env?.map (fun env => substHolTyChecked 64 env ty) with
      | some (.ok ty') => ty'
      | _ => ty
  match head with
  | .const n ty => .const n (fit n ty args)
  | .app (.const n ty) (.var v vty) => -- a container maker and its hidden identity
    if vty == identityTy then .app (.const n (fit n ty (.var v vty :: args))) (.var v vty) else head
  | _ => head

/-- An argument like `Std.HashMap.new ()` cannot determine its own key
    and value types. A concrete parameter or record field can supply them.
    Only specialize the declared constant. Keep the actual arguments and
    their binder types unchanged, and check the full resulting application. -/
private def fitArgument (thy : HolTheory) (want : HolTy) (arg : HolTerm) : Option HolTerm := do
  guard (holTyVars? 64 want == some [] && holTermTy? 1024 arg != some want)
  let rec spine (t : HolTerm) (args : List HolTerm) : HolTerm × List HolTerm :=
    match t with
    | .app f x => spine f (x :: args)
    | _ => (t, args)
  let (.const n _, xs) := spine arg [] | none
  let d <- thy.findDef n
  guard (d.params.length == xs.length)
  let env <- matchHolTy 64 [] d.retTy want
  let env <- (d.params.zip xs).foldlM (fun e ((_, p), x) => do
    matchHolTy 64 e p (<- holTermTy? 1024 x)) env
  let decl := d.params.foldr (fun (_, ty) acc => HolTy.arrow ty acc) d.retTy
  let ty <- (substHolTyChecked 64 env decl).toOption
  let t := HolTerm.mkAppChain (.const n ty) xs
  guard ((holTermTyInChecked 1024 (some thy) t).toOption == some want)
  return t

private def fitArguments (thy : HolTheory) : HolTy -> List HolTerm -> List HolTerm
  | .arrow p rest, x :: xs => (fitArgument thy p x).getD x :: fitArguments thy rest xs
  | _, xs => xs

/-- A built-in function on floats, vectors, or fixed-width integers, by its name in a program. Proofs also
    have `Int32.ofInt` (the `Int32` with a given value) and `UInt64.value` (the exact value). -/
private def numberHead? (name : String) : Option HolTerm :=
  let types := ["Int32", "UInt32", "UInt64", "Float32", "Vec2", "Vec3", "Vec4"]
  match name.splitOn "." with
  | [tyName, member] =>
    -- Use the executable signatures for bit operations too. Keep special
    -- logical forms (e.g. Float.le and Int.quot) on their existing path.
    let extra := (["Byte", "Int"].contains tyName &&
      ["shl", "lshr", "bitAnd", "bitOr", "wrappingFromInt"].contains member) ||
      (tyName == "Float" && ["toBits", "fromBits", "sin", "cos", "round"].contains member)
    if !extra && !types.contains tyName then none
    else
      let ty := HolTy.adt tyName []
      let ofFixed := (holFixedInt? ty).bind fun f =>
        if name == f.ofInt then some (HolTerm.const name (.arrow .int ty))
        else if name == f.toInt then some (.const name (.arrow ty .int))
        else none
      ofFixed.orElse fun _ =>
        if ty == holFloat32 && ["add", "sub", "mul", "div"].contains member then
          some (.const name (.arrow ty (.arrow ty ty)))
        else
          (lookupBuiltin? tyName member).bind fun (op, scheme) =>
            if op.createsContainer || op.requiresShellLayer || !scheme.quantVars.isEmpty then none
            else ((inferTyToHol 64 [] scheme.ty).toOption).map (.const op.holName)
  | _ => none

/-- Tuple terms use the same structural constructor as exported .xy tuples. -/
private def parseTupleTerm (parse : IPState -> Except VerifyError (HolTerm × IPState))
    (first : HolTerm) (st : IPState) : Except VerifyError (HolTerm × IPState) := do
  let rec tail (fuel : Nat) (cur : IPState) (acc : List HolTerm) :
      Except VerifyError (List HolTerm × IPState) := do
    match fuel with
    | 0 => throw { file := cur.file, line := cur.peek.line, message := "tuple term too large" }
    | n + 1 =>
      if cur.peek.kind != .comma then return (acc.reverse, cur)
      let (x, rest) <- parse cur.advance
      tail n rest (x :: acc)
  let (xs, rest) <- tail 32 st [first]
  let (_, rest) <- expectKind .rParen "`)`" rest
  let some tys := xs.mapM (holTermTy? 1024)
    | throw { file := st.file, line := st.peek.line, message := "cannot infer tuple field types" }
  return (.ctorApp "_Tuple" "_Tuple" xs (.tuple tys), rest)

/-- Term guards, not Isar's `case Ctor =>` proof branches. Only a guard head stops
    at an unparenthesized `->`; parentheses still admit logical implication. -/
private def parseGuardTerm (parse : IPState -> Bool -> Except VerifyError (HolTerm × IPState))
    (stopAtArrow : Bool) (st : IPState) : Except VerifyError (HolTerm × IPState) :=
  let rec branches (fuel : Nat) (s : IPState) : Except VerifyError (HolTerm × IPState) :=
    match fuel with
    | 0 => .error { file := s.file, line := s.peek.line, message := "too many guard branches" }
    | n + 1 => do
      let (_, s1) <- expectKind .pipe "`|` (guards must end with `| otherwise -> ...`)" s
      if peekKw "otherwise" s1 then
        let (_, s2) <- expectKind .arrow "`->` after `otherwise`" s1.advance
        parse s2 stopAtArrow
      else
        let (cond, s2) <- parse s1 true
        let (_, s3) <- expectKind .arrow "`->` after guard condition" s2
        let (body, s4) <- parse s3 false
        let (rest, s5) <- branches n s4
        return (.ite cond body rest, s5)
  branches (st.toks.size - st.pos) st

/-- An absent payload cannot determine its type. In `(Nothing : Maybe a)` or
    `(Ok x : Result e a)`, check the *whole* constructor against the given result
    type, including the fields that were present. This is not a cast. -/
private def annotatedCtor (thy : HolTheory) (adt ctor : String) (args : List HolTerm)
    (colon : IPState) : Except VerifyError (HolTerm × IPState) := do
  let (ty, rest) <- parseHolTy 32 colon.advance
  let _ <- expectKind .rParen "`)` after constructor type" rest
  let t := HolTerm.ctorApp adt ctor args ty
  let _ <- (holTermTyInChecked 1024 (some thy) t).mapError fun msg =>
    { file := colon.file, line := colon.peek.line, message := msg : VerifyError }
  return (t, rest)

/-- Parse a `HolTerm` expression using `thy` and active typed variable environment `varEnv`. -/
private def parseHolTerm (fuel : Nat) (thy : HolTheory) (varEnv : List (String × HolTy))
    (st : IPState) (stopAtArrow : Bool := false) (inParens : Bool := false) :
    Except VerifyError (HolTerm × IPState) :=
  match fuel with
  | 0 => .error { file := st.file, line := st.peek.line, message := "formula parser fuel exhausted" }
  | fuel' + 1 =>
    if peekKw "forall" st then do
      let (bs, s1) <- parseBinders 16 st.advance []
      if bs.isEmpty then
        .error { file := st.file, line := st.peek.line, message := "expected `(x : T)` binder after `forall`" }
      else do
        let (_, s2) <- expectKind .dot "`.`" s1
        let (body, s3) <- parseHolTerm fuel' thy (bs.reverse ++ varEnv) s2 stopAtArrow
        return (HolTerm.mkForalls bs body, s3)
    else if peekKw "exists" st then do
      let (bs, s1) <- parseBinders 16 st.advance []
      if bs.isEmpty then
        .error { file := st.file, line := st.peek.line, message := "expected `(x : T)` binder after `exists`" }
      else do
        let (_, s2) <- expectKind .dot "`.`" s1
        let (body, s3) <- parseHolTerm fuel' thy (bs.reverse ++ varEnv) s2 stopAtArrow
        return (bs.foldr (fun (n, t) acc => .exists n t acc) body, s3)
    else if peekKw "case" st then
      parseGuardTerm (fun s stop => parseHolTerm fuel' thy varEnv s stop) stopAtArrow st.advance
    else if peekKw "if" st then
      .error { file := st.file, line := st.peek.line,
               message := "use `case | condition -> value | otherwise -> fallback` instead of `if ... then ... else ...`" }
    else
      -- Precedence ladder: imp -> or -> and -> not -> cmp -> add -> mul -> neg -> app -> atom
      let parseAtom (s : IPState) : Except VerifyError (HolTerm × IPState) :=
        match s.peek.kind with
        | .intLit n => .ok (.intLit n, s.advance)
        | .floatLit raw fv => .ok (.floatLit raw fv, s.advance)
        | .fixedLit n ty => do return (<- fixedLiteral s.file s.peek.line n ty, s.advance)
        | .float32Lit fv => .ok (.float32Lit (toString fv) fv, s.advance)
        | .strLit str => .ok (.strLit str, s.advance)
        | .charLit ch => .ok (.charLit ch, s.advance)
        | .lParen => do
          if s.advance.peek.kind == .rParen then return (.const "()" .unit, s.advance.advance)
          if s.advance.peek.kind == .lBracket then
            let (_, r) <- expectKind .rBracket "`]` in an empty array" s.advance.advance
            let (_, r) <- expectKind .colon "`: Array T` on an empty array" r
            let (ty, r) <- parseHolTy 64 r
            let (_, r) <- expectKind .rParen "`)`" r
            unless ty matches .array _ do
              throw { file := s.file, line := s.peek.line, message := "expected an array type for `[]`" }
            return (.ctorApp "_Array" "_Array" [] ty, r)
          let (e, s1) <- parseHolTerm fuel' thy varEnv s.advance (inParens := true)
          if s1.peek.kind == .comma then
            return <- parseTupleTerm (fun st => parseHolTerm fuel' thy varEnv st) e s1
          let (_, s2) <- expectKind .rParen "`)`" s1
          if s2.peek.kind == .dot then
            match s2.advance.peek.kind with
            | .ident fldPath =>
              let proj <- projectRecordFields thy s.file s2.peek.line e (fldPath.splitOn ".")
              return (proj, s2.advance.advance)
            | _ => .error { file := s.file, line := s2.peek.line, message := "expected record field name after `.`" }
          else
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
              -- Each mention of a container maker is a separate call, so it gets its own unknown identity.
              if d.isContainerMaker then
                .ok (.app (.const name fnTy) (.var s!"{identityParam}{s.pos}" identityTy), s.advance)
              else .ok (.const name fnTy, s.advance)
            | none =>
              match lookupCtorInTheory thy name with
              | some (adt, cdef) =>
                if cdef.fieldTys.isEmpty then
                  if inParens && s.pos == st.pos && s.advance.peek.kind == .colon then
                    annotatedCtor thy adt.name name [] s.advance
                  else if adt.typeParams.isEmpty then
                    .ok (.ctorApp adt.name cdef.name [] (.adt adt.name []), s.advance)
                  else
                    .error { file := s.file, line := s.peek.line
                           , message := s!"nullary polymorphic constructor `{name}` requires a type: `({name} : {adt.name} ...)`" }
                else
                  let cTy := cdef.fieldTys.foldr (fun pt acc => .arrow pt acc) (.adt adt.name (adt.typeParams.map .tvar))
                  .ok (.const name cTy, s.advance)
              | none =>
                if name == "i64Min" then .ok (.intLit i64Min, s.advance)
                else if name == "i64Max" then .ok (.intLit i64Max, s.advance)
                else if let some head := numberHead? name then .ok (head, s.advance)
                else
                  -- Built-in HOL predicate/function heads (explicit allowlist — reject unknown identifiers!)
                  let builtinHeads :=
                    ["inI64", "inByte", "isFinite", "Float.isFinite",
                     "Int.quot", "Int.rem", "Ord.compare", "Int.compare", "Bool.compare", "Unit.compare",
                     "Box.new", "Box.get", "Box.unbox",
                     "Byte.toInt", "Byte.fromInt", "Byte.add", "Byte.sub", "Byte.compare",
                     "Char.fromInt", "Char.toInt", "Char.compare",
                     "Float.le", "Float.lt", "Float.gt", "Float.ge", "Float.compare",
                     "Float.add", "Float.sub", "Float.mul", "Float.div",
                     "Float.neg", "Float.abs", "Float.sqrt", "Float.fromInt",
                     "String.length", "String.byteAt", "String.asBytes", "String.append", "String.fromInt",
                     "String.compare", "String.fromUtf8", "String.slice", "String.isBoundary", "String.pushChar",
                     "StrSlice.charAt", "StrSlice.trySub",
                     "Array.length", "Array.get", "Array.set", "Array.push", "Array.replicate", "Array.swap", "Array.append",
                     "Arena.alloc", "Arena.get", "Arena.len"]
                  if builtinHeads.contains name then
                    .ok (.const name (.tvar "_builtin"), s.advance)
                  else
                    let parts := name.splitOn "."
                    let rec findDefPrefix (k : Nat) : Option (HolTerm × List String) :=
                      match k with
                      | 0 => none
                      | k' + 1 =>
                        let cand := String.intercalate "." (parts.take k)
                        match thy.findDef cand with
                        | some d => if d.params.isEmpty then some (.const cand d.retTy, parts.drop k) else findDefPrefix k'
                        | none => findDefPrefix k'
                    match parts with
                    | root :: f1 :: restFlds =>
                      let baseAndFields? : Option (HolTerm × List String) :=
                        match varEnv.find? (fun (k, _) => k == root) with
                        | some (_, ty) => some (.var root ty, f1 :: restFlds)
                        | none => findDefPrefix (parts.length - 1)
                      match baseAndFields? with
                      | some (bt, flds) => do
                        let proj <- projectRecordFields thy s.file s.peek.line bt flds
                        return (proj, s.advance)
                      | none =>
                        .error { file := s.file, line := s.peek.line, message := s!"unknown identifier `{name}`" }
                    | _ =>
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
        -- A maker without all its arguments is a function value with one frozen identity (see `HolExport`).
        let partialMaker? (t : HolTerm) (given : Nat) : Option String :=
          match t with
          | .app (.const n _) (.var _ ty) =>
            (thy.findDef n).bind fun d =>
              if ty == identityTy && d.isContainerMaker && given + 1 < d.params.length then some n else none
          | _ => none
        if let some n := (partialMaker? head args.length).orElse (fun _ => args.findSome? (partialMaker? · 0)) then
          .error { file := s.file, line := s.peek.line
                 , message := s!"`{n}` creates a new container, so a proof can only mention it with all its arguments" }
        let args := match head with
          | .const _ ty => fitArguments thy ty args
          | _ => args
        let head := instantiateHeadTypes thy head args
        if let .const name _ := head then
          if let some t := numberCall? name args then return (t, s2)
        match head, args with
        | .const name (.tvar "_builtin"), [] =>
          .error { file := s.file, line := s.peek.line, message := s!"built-in HOL operator `{name}` requires arguments" }
        | _, [] => return (head, s2)
        | .const "Box.new" (.tvar "_builtin"), [a] | .const "Box.unbox" (.tvar "_builtin"), [a]
        | .const "Box.get" (.tvar "_builtin"), [a] => return (a, s2)
        | .const "inI64" (.tvar "_builtin"), [a] => return (HolTerm.inI64 a, s2)
        | .const "inByte" (.tvar "_builtin"), [a] => return (HolTerm.inByte a, s2)
        | .const "Byte.toInt" (.tvar "_builtin"), [a] => return (HolTerm.byteToInt a, s2)
        | .const "isFinite" (.tvar "_builtin"), [a] =>
          return (if holTermTy? 1024 a == some holFloat32 then HolTerm.isFinite32 a else HolTerm.isFinite a, s2)
        | .const "Float.isFinite" (.tvar "_builtin"), [a] => return (HolTerm.isFinite a, s2)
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
        | .const "Ord.compare" (.tvar "_builtin"), [a, b] =>
          -- Keep the same opaque, type-indexed comparator as the Core export.
          -- In particular this grants no order laws for user-defined instances.
          match holTermTy? 1024 a with
          | some ty =>
            let cmp := HolTerm.const "Ord.compare" (.arrow ty (.arrow ty (.adt "Ordering" [])))
            return (.app (.app cmp a) b, s2)
          | none => .error { file := s.file, line := s.peek.line, message := "cannot infer `Ord.compare` operand type" }
        | .const "Int.compare" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "Int.compare" (.arrow .int (.arrow .int (.adt "Ordering" [])))) a) b, s2)
        | .const "Bool.compare" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "Bool.compare" (.arrow .bool (.arrow .bool (.adt "Ordering" [])))) a) b, s2)
        | .const "Unit.compare" (.tvar "_builtin"), [a, b] =>
          return (.app (.app (.const "Unit.compare" (.arrow .unit (.arrow .unit (.adt "Ordering" [])))) a) b, s2)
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
        | .const "String.asBytes" (.tvar "_builtin"), [a] =>
          return (.app (.const "String.asBytes" (.arrow .string (.array .byte))) a, s2)
        | .const "String.byteAt" (.tvar "_builtin"), [a, b] =>
          return (.strByte a b, s2)
        | .const "String.append" (.tvar "_builtin"), [a, b] =>
          return (.strAppend a b, s2)
        | .const "String.slice" (.tvar "_builtin"), [s, i, j] => return (.strPart s i j, s2)
        | .const "String.isBoundary" (.tvar "_builtin"), [s, i] => return (.strBoundary s i, s2)
        | .const "String.pushChar" (.tvar "_builtin"), [s, c] =>
          return (.app (.app (.const "String.pushChar" (.arrow .string (.arrow .char .string))) s) c, s2)
        | .const "StrSlice.charAt" (.tvar "_builtin"), [s, i] => return (.strCharAt s i, s2)
        | .const "StrSlice.trySub" (.tvar "_builtin"), [s, i, j] => return (.strTrySub s i j, s2)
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
        | .const "Array.replicate" (.tvar "_builtin"), [n, v] =>
          match holTermTy? 1024 v with
          | some ety =>
            return (HolTerm.arrReplicate ety n v, s2)
          | none => .error { file := s.file, line := s.peek.line, message := "`Array.replicate` could not infer element type" }
        | .const "Array.swap" (.tvar "_builtin"), [a, i, j] =>
          match holTermTy? 1024 a with
          | some (.array ety) =>
            return (.app (.app (.app (.const "Array.swap" (.arrow (.array ety) (.arrow .int (.arrow .int (.array ety))))) a) i) j, s2)
          | _ => .error { file := s.file, line := s.peek.line, message := "`Array.swap` expects an Array argument" }
        | .const "Array.append" (.tvar "_builtin"), [a, b] =>
          match holTermTy? 1024 a with
          | some (.array ety) =>
            return (HolTerm.arrAppend ety a b, s2)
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
            else if inParens && s.pos == st.pos && s2.peek.kind == .colon then
              annotatedCtor thy adt.name cname cargs s2
            else
              match inferCtorAdtArgs adt cdef cargs with
              | some adtArgs => return (.ctorApp adt.name cname cargs (.adt adt.name adtArgs), s2)
              | none =>
                .error { file := s.file, line := s.peek.line
                       , message := s!"cannot infer polymorphic type arguments for constructor `{cname}`; use `({cname} ... : {adt.name} ...)`" }
          | none => return (HolTerm.mkAppChain head cargs, s2)
        | _, _ => return (HolTerm.mkAppChain head args, s2)

      let parseUnary (s : IPState) : Except VerifyError (HolTerm × IPState) :=
        if s.peek.kind == .minus then
          if let .fixedLit n ty := s.advance.peek.kind then do
            return (<- fixedLiteral s.file s.peek.line (-n) ty, s.advance.advance)
          else do
            let (a, s1) <- parseApp s.advance
            match a with
            | .intLit n => return (.intLit (-n), s1)
            | .floatLit raw fv => return (.floatLit s!"-{raw}" (-fv), s1)
            | .app (.const "Float32.lit" _) (.floatLit _ fv) => return (.float32Lit (toString (-fv)) (-fv), s1)
            | _ => return (((holTermTy? 1024 a).bind (holNumNeg? · a)).getD (.neg a), s1)
        else parseApp s

      -- Operators mean what they mean in a program, at the type of their left side.
      let numBin (op : HolNumOp) (a b : HolTerm) : HolTerm :=
        ((holTermTy? 1024 a).bind (holNumBin? op · a b)).getD (op.onInt a b)
      let numLess (orEq : Bool) (a b : HolTerm) : HolTerm :=
        ((holTermTy? 1024 a).bind (holNumLess? orEq · a b)).getD (if orEq then .le a b else .lt a b)

      let parseMul (s : IPState) : Except VerifyError (HolTerm × IPState) := do
        let (lhs, s1) <- parseUnary s
        let rec loopMul (mf : Nat) (acc : HolTerm) (cs : IPState) :
            Except VerifyError (HolTerm × IPState) :=
          match mf with
          | 0 => .ok (acc, cs)
          | mf' + 1 =>
            match cs.peek.kind with
            | .star => do let (r, s2) <- parseUnary cs.advance; loopMul mf' (numBin .mul acc r) s2
            | .slash => do let (r, s2) <- parseUnary cs.advance; loopMul mf' (numBin .div acc r) s2
            | .percent => do let (r, s2) <- parseUnary cs.advance; loopMul mf' (numBin .mod acc r) s2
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
            | .plus => do let (r, s2) <- parseMul cs.advance; loopAdd af' (numBin .add acc r) s2
            | .minus => do let (r, s2) <- parseMul cs.advance; loopAdd af' (numBin .sub acc r) s2
            | _ => .ok (acc, cs)
        loopAdd 32 lhs s1

      let parseCmp (s : IPState) : Except VerifyError (HolTerm × IPState) := do
        let (lhs, s1) <- parseAdd s
        match s1.peek.kind with
        | .eq => do let (r, s2) <- parseAdd s1.advance; return (.eq lhs r, s2)
        | .neq => do let (r, s2) <- parseAdd s1.advance; return (.neq lhs r, s2)
        | .lt => do let (r, s2) <- parseAdd s1.advance; return (numLess false lhs r, s2)
        | .le => do let (r, s2) <- parseAdd s1.advance; return (numLess true lhs r, s2)
        | .gt => do let (r, s2) <- parseAdd s1.advance; return (numLess false r lhs, s2)
        | .ge => do let (r, s2) <- parseAdd s1.advance; return (numLess true r lhs, s2)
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
        if !stopAtArrow && s1.peek.kind == .arrow then do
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

private def parseTactic (st : IPState) (editStart : Nat) : Except VerifyError (IsarTactic × IPState) :=
  let t := st.peek
  match t.kind with
  | .ident "arith" => .ok (.arith, st.advance)
  | .ident "refl" => .ok (.refl, st.advance)
  | .ident "assumption" => .ok (.assumption, st.advance)
  | .ident "hammer" => .ok (.hammer editStart (t.editStart + 6), st.advance)
  | .ident "exact" => do
    let (n, s1) <- expectIdent "hypothesis/theorem name after `exact`" st.advance
    return (.exact n, s1)
  | .ident "simp" => do
    let (ns, s1) <- parseBracketIdents st.advance
    return (.simp ns, s1)
  | .ident "auto" => do
    let (ns, s1) <- parseBracketIdents st.advance
    return (.auto ns, s1)
  | .ident "rewrite" => do
    let (ns, s1) <- parseBracketIdents st.advance
    return (.rewrite ns, s1)
  | .ident "grind" => do
    let (ns, s1) <- parseBracketIdents st.advance
    return (.grind ns, s1)
  | .ident "blast" => do
    let (ns, s1) <- parseBracketIdents st.advance
    return (.blast ns, s1)
  | _ => .error { file := st.file, line := t.line, message := "expected tactic (`arith`, `simp`, `auto`, `rewrite`, `grind`, `blast`, `exact`, `assumption`, `refl`, `hammer`)" }

mutual
  private def parseIsarProof (fuel : Nat) (thy : HolTheory) (varEnv : List (String × HolTy))
      (st : IPState) : Except VerifyError (IsarProof × IPState) :=
    match fuel with
    | 0 => .error { file := st.file, line := st.peek.line, message := "proof parser fuel exhausted" }
    | fuel' + 1 =>
      let ln := st.peek.line
      if peekKw "by" st then do
        let (tac, s1) <- parseTactic st.advance st.peek.editStart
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
              if ["fix", "assume", "have", "unfold", "rewrite", "obtain", "cases", "cases_or", "case", "induction", "induct_int", "show", "by", "qed"].contains s then
                .ok (ns.reverse, cur)
              else
                let next := if cur.advance.peek.kind == .comma then cur.advance.advance else cur.advance
                readNames nf' next (s :: ns)
            | _ => .ok (ns.reverse, cur)
        let (ns, s1) <- readNames 16 st.advance []
        parseIsarSteps fuel' thy varEnv s1 (.unfold ns ln :: acc)
      else if peekKw "rewrite" st then do
        let (ns, s1) <- parseBracketIdents st.advance
        parseIsarSteps fuel' thy varEnv s1 (.rewriteStep ns ln :: acc)
      else if peekKw "obtain" st then do
        let (_, s1) <- expectKind .lParen "`(` after `obtain`" st.advance
        let (vn, s2) <- expectIdent "witness variable name after `obtain (`" s1
        let (_, s3) <- expectKind .colon "`:`" s2
        let (vt, s4) <- parseHolTy 32 s3
        let (_, s5) <- expectKind .rParen "`)`" s4
        let (_, s6) <- expectKw "where" s5
        let (hn, s7) <- expectIdent "hypothesis name after `where`" s6
        let (_, s8) <- expectKind .colon "`:`" s7
        let nextEnv := (vn, vt) :: varEnv
        let (prop, s9) <- parseHolTerm 64 thy nextEnv s8
        let (_, s10) <- expectKw "from" s9
        let (fromN, s11) <- expectIdent "existential hypothesis/theorem name after `from`" s10
        parseIsarSteps fuel' thy nextEnv s11 (.obtainStep vn vt hn prop fromN ln :: acc)
      else if peekKw "cases_or" st then do
        let (hn, s1) <- expectIdent "disjunction hypothesis/theorem name after `cases_or`" st.advance
        let (_, s2) <- expectKw "case" s1
        let (_, s3) <- expectKw "Left" s2
        let (lName, s4) <- expectIdent "left branch hypothesis name" s3
        let (_, s5) <- expectKind .fatArrow "`=>`" s4
        let (lSteps, s6) <- parseIsarSteps fuel' thy varEnv s5 []
        let (_, s7) <- expectKw "case" s6
        let (_, s8) <- expectKw "Right" s7
        let (rName, s9) <- expectIdent "right branch hypothesis name" s8
        let (_, s10) <- expectKind .fatArrow "`=>`" s9
        let (rSteps, s11) <- parseIsarSteps fuel' thy varEnv s10 []
        parseIsarSteps fuel' thy varEnv s11 (.casesOrStep hn lName lSteps rName rSteps ln :: acc)
      else if peekKw "induct_int" st then do
        let (vn, s1) <- expectIdent "integer variable name after `induct_int`" st.advance
        let (_, s2) <- expectKind .ge "`>=`" s1
        let (baseTerm, s3) <- parseHolTerm 64 thy varEnv s2
        let (ihName, s4) <-
          if peekKw "with" s3 then expectIdent "induction hypothesis name after `with`" s3.advance
          else .ok ("ih", s3)
        let (_, s5) <- expectKind .fatArrow "`=>`" s4
        let (bSteps, s6) <- parseIsarSteps fuel' thy ((vn, .int) :: varEnv) s5 []
        parseIsarSteps fuel' thy varEnv s6 (.intInductionStep vn baseTerm ihName bSteps ln :: acc)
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
        let (tac, s1) <- parseTactic st.advance st.peek.editStart
        parseIsarSteps fuel' thy varEnv s1 (.finishBy tac ln (peekKw "case" s1) :: acc)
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
    else if peekKw "invariant" st then do
      let (name, s1) <- expectIdent "`function.loop` after `invariant`" st.advance
      let (_, s2) <- expectKind .colon "`:`" s1
      let some f := thy.findDef name |
        throw { file := st.file, line := ln, message := s!"unknown named loop `{name}`" }
      let args := if f.isContainerMaker then f.params.drop 1 else f.params
      if !name.contains '.' || args.isEmpty || !args.all (fun p => p.1.endsWith loopParamSuffix) then
        throw { file := st.file, line := ln, message := "`invariant` expects a named loop `function.loop`" }
      let params := args.map fun (n, t) => ((n.dropEnd loopParamSuffix.length).toString, t)
      let (prop, s3) <- parseHolTerm 64 thy params.reverse s2
      -- A mandatory precondition, not a theorem or a trap-only hint: the caller proves
      -- initialization and each recursive edge proves preservation, even outside strict mode.
      parseIsarDecls fuel' thy s3 (.requiresDecl name params prop ln false :: acc)
    else if peekKw "requires" st || peekKw "traps_unless" st then do
      let trapOnly := peekKw "traps_unless" st
      let (fnName, s1) <- expectIdent "function name after `requires` or `traps_unless`" st.advance
      let (params, s2) <- parseBinders 16 s1 []
      let (_, s3) <- expectKind .colon "`:`" s2
      let (prop, s4) <- parseHolTerm 64 thy params.reverse s3
      parseIsarDecls fuel' thy s4 (.requiresDecl fnName params prop ln trapOnly :: acc)
    else if peekKw "obligation" st then do
      let (vcName, s1) <- expectIdent "obligation name" st.advance
      let (_, s2) <- expectKind .colon "`:`" s1
      let (pr, s3) <- parseIsarProof 64 thy [] s2
      parseIsarDecls fuel' thy s3 (.obligationDecl vcName pr ln :: acc)
    else if peekKw "discharge_all" st then do
      let (_, s1) <- expectKw "by" st.advance
      let (tac, s2) <- parseTactic s1 st.peek.editStart
      parseIsarDecls fuel' thy s2 (.dischargeAllDecl tac ln :: acc)
    else if peekKw "theorem" st then do
      let (tname, s1) <- expectIdent "theorem name" st.advance
      let (_, s2) <- expectKind .colon "`:`" s1
      let (goal, s3) <- parseHolTerm 64 thy [] s2
      let (pr, s4) <- parseIsarProof 64 thy [] s3
      parseIsarDecls fuel' thy s4 (.theoremDecl tname goal pr ln :: acc)
    else
      .error { file := st.file, line := ln, message := "expected `requires`, `traps_unless`, `invariant`, `obligation`, `discharge_all`, or `theorem`" }

def parseIsarFile (file : String) (thy : HolTheory) (src : String) :
    Except VerifyError IsarFile := do
  let toks <- lexIsar src
  let st0 := proofStart file thy toks
  let (_, st1) <- expectKw "proof" st0
  let (modName, st2) <- expectIdent "module name after `proof`" st1
  let (decls, _) <- parseIsarDecls 256 thy st2 []
  return { moduleName := modName, decls := decls }

/-! ### 4. LCF-Verified Isar Proof Executor -/

/-- Syntactically match a `HolTerm` template containing free variable `v` against `target`
    to find a candidate instantiation `v ↦ arg` for LCF-verified `Thm.forallElim`. -/
private def findVarInst (fuel : Nat) (v : String) (pat target : HolTerm) : Option HolTerm :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match pat with
    | .var n _ => if n == v then some target else none
    | .app f1 a1 =>
      match target with
      | .app f2 a2 => (findVarInst fuel' v f1 f2).orElse fun _ => findVarInst fuel' v a1 a2
      | _ => none
    | .eq l1 r1 =>
      match target with
      | .eq l2 r2 => (findVarInst fuel' v l1 l2).orElse fun _ => findVarInst fuel' v r1 r2
      | _ => none
    | .and l1 r1 =>
      match target with
      | .and l2 r2 => (findVarInst fuel' v l1 l2).orElse fun _ => findVarInst fuel' v r1 r2
      | _ => none
    | .or l1 r1 =>
      match target with
      | .or l2 r2 => (findVarInst fuel' v l1 l2).orElse fun _ => findVarInst fuel' v r1 r2
      | _ => none
    | .imp l1 r1 =>
      match target with
      | .imp l2 r2 => (findVarInst fuel' v l1 l2).orElse fun _ => findVarInst fuel' v r1 r2
      | _ => none
    | .add l1 r1 =>
      match target with
      | .add l2 r2 => (findVarInst fuel' v l1 l2).orElse fun _ => findVarInst fuel' v r1 r2
      | _ => none
    | .sub l1 r1 =>
      match target with
      | .sub l2 r2 => (findVarInst fuel' v l1 l2).orElse fun _ => findVarInst fuel' v r1 r2
      | _ => none
    | .mul l1 r1 =>
      match target with
      | .mul l2 r2 => (findVarInst fuel' v l1 l2).orElse fun _ => findVarInst fuel' v r1 r2
      | _ => none
    | .lt l1 r1 =>
      match target with
      | .lt l2 r2 => (findVarInst fuel' v l1 l2).orElse fun _ => findVarInst fuel' v r1 r2
      | _ => none
    | .le l1 r1 =>
      match target with
      | .le l2 r2 => (findVarInst fuel' v l1 l2).orElse fun _ => findVarInst fuel' v r1 r2
      | _ => none
    | .not b1 => match target with | .not b2 => findVarInst fuel' v b1 b2 | _ => none
    | .neg b1 => match target with | .neg b2 => findVarInst fuel' v b1 b2 | _ => none
    | .ite c1 t1 e1 =>
      match target with
      | .ite c2 t2 e2 =>
        ((findVarInst fuel' v c1 c2).orElse fun _ => findVarInst fuel' v t1 t2).orElse fun _ => findVarInst fuel' v e1 e2
      | _ => none
    | .ctorApp _ _ as1 _ =>
      match target with
      | .ctorApp _ _ as2 _ => (as1.zip as2).findSome? (fun (x, y) => findVarInst fuel' v x y)
      | _ => none
    | _ => none

/-- Strip leading universal quantifiers from a pattern term so `findVarInst` can match
    multi-quantifier theorems (`forall a. forall b. ...`) against an unquantified `goal`,
    returning `none` if the searched variable `v` is shadowed by an inner quantifier. -/
private def stripOuterForallsForVar (v : String) : Nat -> HolTerm -> Option HolTerm
  | 0, t => some t
  | fuel' + 1, .forall v' _ body =>
    if v' == v then none else stripOuterForallsForVar v fuel' body
  | _, t => some t

private def tryInstantiateThm (fuel : Nat) (th : Thm) (goal : HolTerm) : Option Thm :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if alphaEq 1024 th.concl goal then some th
    else
      match th.concl with
      | .forall v _ body =>
        let matchedArg :=
          (findVarInst 256 v body goal).orElse fun _ =>
            match stripOuterForallsForVar v 16 body with
            | some matrix => findVarInst 256 v matrix goal
            | none => none
        match matchedArg with
        | some arg =>
          match Thm.forallElim arg th with
          | .ok th' => tryInstantiateThm fuel' th' goal
          | .error _ => none
        | none => none
      | _ => none

private def partitionPremises (file : String) (line : Nat) (thy : HolTheory)
    (namedHyps : List (String × HolTerm)) (provedThms : List (String × Thm))
    (names : List String) (requireFound : Bool := false) : Except VerifyError (List String × List Thm) :=
  names.foldlM (fun (acc : List String × List Thm) n =>
    let (defs, thms) := acc
    match thy.findDef n with
    | some _ => .ok (defs ++ [n], thms)
    | none =>
      match namedHyps.find? (fun (k, _) => k == n) with
      | some (_, h) =>
        match Thm.assume h with
        | .ok th => .ok (defs, thms ++ [th])
        | .error msg => .error { file := file, line := line, message := msg }
      | none =>
        match provedThms.find? (fun (k, _) => k == n) with
        | some (_, th) => .ok (defs, thms ++ [th])
        | none =>
          if requireFound then
            .error { file := file, line := line, message := s!"unknown definition, hypothesis, or theorem `{n}`" }
          else
            .ok (defs ++ [n], thms)) ([], [])

/-- `forall v. goal` and the type of `v`, if `v` is a variable already in scope, such as a field that an
    earlier `case` introduced. This lets `induction v` split it. -/
def generalizeOver? (v : String) (goal : HolTerm) : Option (HolTy × HolTerm) :=
  match (freeVarTypesChecked 1024 goal).toOption.bind (·.find? (fun (name, _) => name == v)) with
  | some (_, ty@(.adt _ _)) => some (ty, .forall v ty goal)
  | _ => none

/-- Single source of branch goals for proof checking, goal extraction and discovery.
    Only direct recursive fields receive an IH. `Thm.adtInduction` independently
    checks the constructors, field types, freshness, premises and conclusions. -/
def inductionCaseGoal (v : String) (adtName : String) (adtArgs : List HolTy) (body : HolTerm)
    (ctor : String) (params : List (String × HolTy)) : Except String (HolTerm × List (String × HolTerm)) := do
  let ty := HolTy.adt adtName adtArgs
  let term := HolTerm.ctorApp adtName ctor (params.map fun (n, t) => .var n t) ty
  let goal <- substTermChecked 1024 v term body
  let ihs <- (params.filter (·.2 == ty)).mapM fun (n, t) => do
    return (s!"ih_{n}", <- substTermChecked 1024 v (.var n t) body)
  return (goal, ihs)

/-- Preserve the accumulator binders in `body`. Target extraction, native
    search and replay must choose the same fresh names, even for shadowed `k`. -/
def intInductionStep (v ih : String) (base body : HolTerm) (hyps : List (String × HolTerm)) :
    Except String (List (String × HolTerm)) := do
  let outer <- hyps.flatMapM fun (_, p) => freeVarNamesChecked 1024 p
  let k := freshAvoid "k" (v :: (<- freeVarNamesChecked 1024 base) ++ outer ++ (<- freeVarNamesChecked 1024 body))
  let smaller := HolTerm.and (.le base (.var k .int)) (.lt (.var k .int) (.var v .int))
  let step := HolTerm.forall k .int (.imp smaller (<- substTermChecked 1024 v (.var k .int) body))
  return hyps ++ [(s!"_ge_{v}", .le base (.var v .int)), (ih, step)]

def runTactic (file : String) (line : Nat) (thy : HolTheory)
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
        match tryInstantiateThm 8 th goal with
        | some thInst => .ok thInst
        | none => .error { file := file, line := line, message := s!"`exact {name}` failed: theorem `{th.concl.render}` does not match `{goal.render}`" }
      | none => .error { file := file, line := line, message := s!"unknown hypothesis or theorem `{name}`" }
  | .arith => liftK (tacticArith hyps goal)
  | .simp names => do
    let (defs, thms) <- partitionPremises file line thy namedHyps provedThms names
    liftK (tacticSimpWithThms thy defs thms hyps goal)
  | .auto names => do
    let (defs, thms) <- partitionPremises file line thy namedHyps provedThms names
    liftK (tacticAutoWithThms thy defs thms hyps goal)
  | .rewrite names => do
    let (_, thms) <- partitionPremises file line thy namedHyps provedThms names true
    liftK (tacticRewrite thy thms hyps goal)
  | .grind names => do
    let (defs, thms) <- partitionPremises file line thy namedHyps provedThms names
    liftK (HolSteps.grindWithSteps thy defs thms hyps goal)
  | .blast names => do
    let (defs, thms) <- partitionPremises file line thy namedHyps provedThms names
    liftK (tacticBlast thy defs thms hyps goal)
  | .hammer _ _ =>
    .error { file := file, line := line, message := "unreplaced `by hammer` placeholder — run `xylem hammer <file>` to synthesize an offline proof" }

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
        | .rewriteStep names ln => do
          let (_, thms) <- partitionPremises file ln thy namedHyps provedThms names true
          let (g2, thFwd) <- liftK ln (rewriteGoalStep thy thms (namedHyps.map Prod.snd) goal)
          let thBack <- liftK ln (Thm.sym thFwd)
          let thRest <- checkIsarSteps fuel' file ln thy namedHyps provedThms rest g2
          let thRaw <- liftK ln (Thm.eqMp thBack thRest)
          liftK ln (dischargeExtraHyps (namedHyps.map Prod.snd) thRaw)
        | .obtainStep vName vTy hName prop fromName ln => do
          let thEx <-
            match namedHyps.find? (fun (k, _) => k == fromName) with
            | some (_, h) => liftK ln (Thm.assume h)
            | none =>
              match provedThms.find? (fun (k, _) => k == fromName) with
              | some (_, th) => .ok th
              | none => .error { file := file, line := ln, message := s!"`obtain ... from {fromName}`: unknown hypothesis or theorem `{fromName}`" }
          match thEx.concl with
          | .exists origV origTy body =>
            if origTy != vTy then
              .error { file := file, line := ln, message := s!"`obtain ({vName} : {vTy.render})`: expected witness type `{origTy.render}`" }
            else do
              let expectedProp <- liftK ln (substTermChecked 1024 origV (.var vName vTy) body)
              if !alphaEq 1024 expectedProp prop then
                .error { file := file, line := ln, message := s!"`obtain` witness property `{prop.render}` does not match `{expectedProp.render}`" }
              else do
                let thRest <- checkIsarSteps fuel' file ln thy (namedHyps ++ [(hName, expectedProp)]) provedThms rest goal
                liftK ln (Thm.existsElim vName vTy thEx thRest)
          | _ =>
            .error { file := file, line := ln, message := s!"`obtain ... from {fromName}` expects an existential formula, got `{thEx.concl.render}`" }
        | .casesOrStep hName leftName leftSteps rightName rightSteps ln =>
          if !rest.isEmpty then
            .error { file := file, line := ln, message := "unreachable steps after terminal `cases_or`" }
          else do
            let thOr <-
              match namedHyps.find? (fun (k, _) => k == hName) with
              | some (_, h) => liftK ln (Thm.assume h)
              | none =>
                match provedThms.find? (fun (k, _) => k == hName) with
                | some (_, th) => .ok th
                | none => .error { file := file, line := ln, message := s!"`cases_or {hName}`: unknown hypothesis or theorem `{hName}`" }
            match thOr.concl with
            | .or p q => do
              let thL <- checkIsarSteps fuel' file ln thy (namedHyps ++ [(leftName, p)]) provedThms leftSteps goal
              let thR <- checkIsarSteps fuel' file ln thy (namedHyps ++ [(rightName, q)]) provedThms rightSteps goal
              liftK ln (Thm.disjElim thOr thL thR)
            | _ =>
              .error { file := file, line := ln, message := s!"`cases_or {hName}` expects a disjunction `P \\/ Q`, got `{thOr.concl.render}`" }
        | .intInductionStep vName baseTerm ihName bSteps ln =>
          if !rest.isEmpty then
            .error { file := file, line := ln, message := "unreachable steps after terminal `induct_int`" }
          else
            match goal with
            | .forall origV .int (.imp (.le baseG (.var vG .int)) body) =>
              if vG != origV || !alphaEq 1024 baseTerm baseG then
                .error { file := file, line := ln, message := s!"`induct_int {vName} >= {baseTerm.render}` expects goal `forall (n : Int). {baseTerm.render} <= n -> ...`, got `{goal.render}`" }
              else do
                let body' <-
                  if origV == vName then .ok body
                  else do
                    let bfvs <- liftK ln (freeVarNamesChecked 1024 body)
                    if bfvs.contains vName then
                      .error { file := file, line := ln, message := s!"`induct_int {vName}` clashes with existing free variable `{vName}` in goal" }
                    else liftK ln (substTermChecked 1024 origV (.var vName .int) body)
                let outerHyps := namedHyps.map Prod.snd
                let stepHyps <- liftK ln (intInductionStep vName ihName baseTerm body' namedHyps)
                let thStep <- checkIsarSteps fuel' file ln thy stepHyps provedThms bSteps body'
                liftK ln (Thm.intInduction vName baseTerm body' outerHyps thStep)
            | _ =>
              .error { file := file, line := ln, message := s!"`induct_int {vName} >= {baseTerm.render}` expects goal `forall ({vName} : Int). {baseTerm.render} <= {vName} -> ...`, got `{goal.render}`" }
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
          else if let some (vTy, general) := generalizeOver? vName goal then do
            let thAll <- checkIsarSteps fuel' file blockLine thy namedHyps provedThms [step] general
            liftK ln (Thm.forallElim (.var vName vTy) thAll)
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
                    let (branchGoal, indHyps) <- liftK ln (inductionCaseGoal vName adtName adtArgs body' cname cParams)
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
        | .finishBy tac ln _ =>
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

/-- Keep the original check through helper calls and module boundaries. Diagnostics and
    coverage can then present the same failure without parsing one another's output. -/
inductive TrapBlocker where
  | check (file : String) (pos : Pos) (fnName kind : String)
  | other (message : String)
  deriving Repr, BEq

instance : ToString TrapBlocker where
  toString
    | .check file pos _ kind => s!"{kind} check at {file}:{pos.line}"
    | .other msg => msg

/-- What is known about traps in the functions of a `core` module, by canonical name. -/
structure TrapStatus where
  /-- Never trap, given their `traps_unless` or `requires` condition. -/
  proven : List String := []
  /-- The proven ones that stay trap-free even if every function they are given can return something
      different on each call, as one that creates containers does. -/
  survivesAny : List String := []
  /-- The rest, with the first check that could not be proved. -/
  unproven : List (String × TrapBlocker) := []
  deriving Repr

/-- Bottom-up verified interface exported across module boundaries (Stage 8, SPEC.md Section 7).
    Carries verified exported function names, transparent `exposedDefs` (respecting opaque exports
    and private helpers), `requires` preconditions (keyed by canonical `Mod$fn`), and LCF-proved
    `theorems` qualified under `Mod.thmName`. -/
structure VerifiedInterface where
  moduleName : String
  layer : Layer
  exportedFns : List String                   -- canonical `Mod$fn`
  exposedDefs : List HolFnDef                 -- qualified `Mod.fn` (only when transparent!)
  opaqueSigStubs : List HolFnDef := []        -- type-only stubs for opaque exported fns (parser only, never unfoldable!)
  preconds : List (String × FnPrecond)        -- `(canonFnName, qualifiedPrecond)`
  theorems : List (String × Thm)              -- `(Mod.thmName, qualifiedThm)`
  containerMakers : List String := []         -- canonical `Mod$fn` that create containers (all layers)
  trapStatus? : Option TrapStatus := none     -- `core` modules under `no_traps_in_core`, once checked
  deriving Repr

/-- Conditions a caller has to prove. `traps_unless` ones only bind callers checked for trap-freedom. -/
def activePreconds (checkTraps : Bool) (ifaces : List VerifiedInterface) : List (String × FnPrecond) :=
  (ifaces.flatMap (·.preconds)).filter (fun (_, pc) => checkTraps || !pc.trapOnly)

/-- Fail-closed check for whether `t` references any private function in `privateFnNames`
    or hidden constructor in `hiddenCtors` (returns `true` at fuel 0 so depth-exceeded terms
    can never leak private internals across module boundaries). -/
def termLeaksPrivateChecked (fuel : Nat) (privateFnNames hiddenCtors : List String)
    (t : HolTerm) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match t with
    | .const n _ => privateFnNames.contains n || hiddenCtors.contains n
    | .app f a =>
      termLeaksPrivateChecked fuel' privateFnNames hiddenCtors f
      || termLeaksPrivateChecked fuel' privateFnNames hiddenCtors a
    | .lam _ _ b | .forall _ _ b | .exists _ _ b | .not b | .neg b =>
      termLeaksPrivateChecked fuel' privateFnNames hiddenCtors b
    | .eq l r | .and l r | .or l r | .imp l r
    | .add l r | .sub l r | .mul l r | .ediv l r | .emod l r
    | .lt l r | .le l r =>
      termLeaksPrivateChecked fuel' privateFnNames hiddenCtors l
      || termLeaksPrivateChecked fuel' privateFnNames hiddenCtors r
    | .ite c t1 t2 =>
      termLeaksPrivateChecked fuel' privateFnNames hiddenCtors c
      || termLeaksPrivateChecked fuel' privateFnNames hiddenCtors t1
      || termLeaksPrivateChecked fuel' privateFnNames hiddenCtors t2
    | .ctorApp _ cn es _ =>
      hiddenCtors.contains cn
      || es.any (termLeaksPrivateChecked fuel' privateFnNames hiddenCtors ·)
    | .matchCtor s _ brs _ =>
      termLeaksPrivateChecked fuel' privateFnNames hiddenCtors s
      || brs.any (fun (cn, _, b) =>
          hiddenCtors.contains cn
          || termLeaksPrivateChecked fuel' privateFnNames hiddenCtors b)
    | .var _ _ | .intLit _ | .boolLit _ | .charLit _ | .strLit _ | .floatLit _ _ => false

def TModule.holPublicValues (tm : TModule) : List String :=
  tm.exports.filterMap fun ex => if ex.kind == .value then some ex.name else none

/-- Only the defining module can hide a constructor. An open type from
    another module need not be re-exported by every proof client. -/
def TModule.holHiddenCtors (tm : TModule) : List String :=
  let opened := tm.exports.filterMap fun ex => if ex.kind == .openType then some ex.name else none
  let hidden (name label : String) := name == qualifyName tm.name false label && !opened.contains label
  let adts := tm.adts.flatMap fun a =>
    if !a.isBuiltin && !a.isOpaqueExternal && hidden a.name a.displayName then a.ctors.map (·.name)
    else []
  let records := tm.records.filterMap fun r =>
    if !r.isOpaqueExternal && hidden r.name r.displayName then some r.displayName else none
  adts ++ records

def TModule.leaksPrivate (tm : TModule) : HolTerm → Bool :=
  let priv := (tm.functions.map (·.displayName)).filter (!tm.holPublicValues.contains ·)
  termLeaksPrivateChecked 1024 priv tm.holHiddenCtors

/-- Build a `VerifiedInterface` for a verified module `tm`, respecting opaque exports and private
    functions so downstream proofs can unfold transparent exported defs, invoke exported theorems,
    and prove `requires` preconditions without ever inspecting opaque internals. -/
def buildVerifiedInterface (tm : TModule) (thy : HolTheory)
    (localPreconds : List FnPrecond) (userTheorems : List (String × Thm)) :
    Except VerifyError VerifiedInterface := do
  let exportedValNames := tm.holPublicValues
  let localDefNames := tm.functions.map (·.displayName)
  let exportedFns : List String :=
    tm.functions.filterMap fun f =>
      if exportedValNames.contains f.displayName then some f.name else none
  let leaksPrivate := tm.leaksPrivate
  let (exposedDefs, opaqueSigStubs) <-
    tm.functions.foldlM
      (fun (acc : List HolFnDef × List HolFnDef) f =>
        let (expD, opqD) := acc
        if exportedValNames.contains f.displayName then
          match thy.defs.find? (fun df => df.name == f.displayName) with
          | none => .ok acc
          | some d =>
            let qName := s!"{tm.name}.{f.displayName}"
            if !leaksPrivate d.body && !d.precond?.any leaksPrivate then
              match renameHolConstsChecked 1024 tm.name localDefNames d.body with
              | .error msg => .error { file := tm.file, line := 1, message := msg }
              | .ok qBody =>
                match d.precond? with
                | none =>
                  .ok (expD ++ [{ d with name := qName, body := qBody, precond? := none }], opqD)
                | some p =>
                  match renameHolConstsChecked 1024 tm.name localDefNames p with
                  | .error msg => .error { file := tm.file, line := 1, message := msg }
                  | .ok qp =>
                    .ok (expD ++ [{ d with name := qName, body := qBody, precond? := some qp }], opqD)
            else
              -- Respect opaque export: expose only signature for downstream term parsing, NEVER body!
              .ok (expD, opqD ++
                [{ name := qName, params := d.params, retTy := d.retTy
                 , body := .const s!"__opaque_{qName}" d.retTy, precond? := none }])
        else
          .ok acc)
      ([], [])
  let expPreconds <-
    localPreconds.foldlM
      (fun (acc : List (String × FnPrecond)) pc =>
        match tm.functions.find? (fun fn => fn.displayName == pc.fnName) with
        | none => .ok acc
        | some f =>
          if exportedValNames.contains f.displayName then
            if leaksPrivate pc.prop then
              .error { file := tm.file, line := f.span.startPos.line
                     , message := s!"public contract for `{f.displayName}` mentions a private helper or hidden constructor; use a public predicate" }
            else match renameHolConstsChecked 1024 tm.name localDefNames pc.prop with
            | .error msg => .error { file := tm.file, line := 1, message := msg }
            | .ok qProp =>
              .ok (acc ++ [(f.name, { pc with fnName := s!"{tm.name}.{f.displayName}", prop := qProp })])
          else
            .ok acc)
      []
  let expTheorems : List (String × Thm) :=
    userTheorems.filterMap fun (tname, th) =>
      if th.hyps.isEmpty && !leaksPrivate th.concl then
        -- Dotted lifted helpers are private and already excluded by `leaksPrivate`.
        -- Passing those names would make qualification reject *every* theorem.
        match Thm.qualifyModuleConsts tm.name exportedValNames th with
        | .ok qTh => some (s!"{tm.name}.{tname}", qTh)
        | .error _ => none
      else none
  return {
    moduleName := tm.name
    layer := tm.layer
    exportedFns := exportedFns
    exposedDefs := exposedDefs
    opaqueSigStubs := opaqueSigStubs
    preconds := expPreconds
    theorems := expTheorems
  }

/-- Monotonic fixed-point taint closure over a call-reference map `defRefMap`:
    adds any definition calling an already-tainted definition until quiescence or `steps = 0`. -/
def closeTaintLoop (defRefMap : List (String × List String)) (steps : Nat)
    (tainted : List String) : List String :=
  match steps with
  | 0 => tainted
  | s' + 1 =>
    let newlyTainted := defRefMap.filterMap fun (dn, refs) =>
      if !tainted.contains dn && refs.any (tainted.contains ·) then some dn else none
    if newlyTainted.isEmpty then tainted
    else closeTaintLoop defRefMap s' (newlyTainted ++ tainted)

/-- Most goals have no partial or pending definitions. In that case there is
    no need to walk every imported function body to rebuild the call graph. -/
def stripFromSeeds (thy : HolTheory) (seeds : List String) : HolTheory :=
  if seeds.isEmpty then thy else
  let allDefNames : List String := thy.defs.map (·.name)
  let defRefMap : List (String × List String) :=
    thy.defs.map fun d => (d.name, termConstRefsChecked allDefNames 1024 d.body)
  let tainted := closeTaintLoop defRefMap (thy.defs.length + 1) seeds
  { thy with defs := thy.defs.filter (fun d => !tainted.contains d.name) }

/-- When termination is optional, absence of a VC is **not** evidence.
    Locally and in discovery, remove the unresolved equations and their callers
    after parsing. With mandatory VCs, `stripTaintedTheory` additionally hides
    pending equations at each proof step. -/
def HolModuleExport.proofTheory (ex : HolModuleExport) : HolTheory :=
  stripFromSeeds ex.theory ex.opaqueRecursion

/-- A relaxed `discharge_all` can certify a nontrivial descent, for example
    using a proved bound on the tick interval. No recursive equation still
    in question or theorem subsequently proved in this file is available.
    Failure merely leaves the corresponding equation opaque. -/
def HolModuleExport.forProofs (ex : HolModuleExport) (tm : TModule) (opts : HolExportOpts)
    (pcs : List FnPrecond) (decls : List IsarDecl) (defs : List HolFnDef) (facts : List (String × Thm)) : HolModuleExport :=
  if ex.opaqueRecursion.isEmpty then ex else
  let prove? := decls.findSome? fun d => match d with
    | .dischargeAllDecl tac ln =>
      let thy := {ex.theory with defs := ex.proofTheory.defs ++ defs}
      some fun goal => (runTactic tm.file ln thy [] facts tac goal).mapError (·.message)
    | _ => none
  ex.retryDescent tm opts pcs prove?

def HolFnDef.signature (d : HolFnDef) : HolFnDef :=
  { d with body := .const s!"__opaque_{d.name}" d.retTy, precond? := none }

/-- Export at most the equations available locally. Keep their signatures
    for parsing, including for legitimate proofs that do not unfold them. -/
def VerifiedInterface.restrictEquations (i : VerifiedInterface) (thy : HolTheory) : VerifiedInterface :=
  let allowed := thy.defs.map fun d => s!"{i.moduleName}.{d.name}"
  let keep (d : HolFnDef) := allowed.contains d.name
  { i with exposedDefs := i.exposedDefs.filter keep
           opaqueSigStubs := i.opaqueSigStubs ++ (i.exposedDefs.filter fun d => !keep d).map HolFnDef.signature }

def HolModuleExport.publish (ex : HolModuleExport) (i : VerifiedInterface) : VerifiedInterface :=
  if ex.opaqueRecursion.isEmpty then i else i.restrictEquations ex.proofTheory

/-- Strip all `partial` functions, recursive functions with undischarged `decreases` VCs, and
    every transitive caller of them from `thy.defs` before checking an obligation or theorem. -/
def stripTaintedTheory (tm : TModule) (thy : HolTheory) (obligations : List ProofObligation)
    (doneVCs : List (String × Thm)) : HolTheory :=
  let partialDefNames : List String :=
    tm.functions.filterMap fun f => if f.isPartial then some f.displayName else none
  let pendingDecFns : List String :=
    obligations.filterMap fun vc =>
      if vc.kind == "decreases" && !(doneVCs.any (fun (n, _) => n == vc.name)) then
        some vc.fnName
      else none
  stripFromSeeds thy (partialDefNames ++ pendingDecFns)

/-- Are the two type lists equal up to renaming type variables? Proof files name them as they like. -/
def sameUpToTypeVars (xs ys : List HolTy) : Bool :=
  match matchHolTy 64 [] (.tuple xs) (.tuple ys) with
  | none => false
  | some env =>
    let targets := env.map Prod.snd
    targets.all (fun t => match t with | .tvar _ => true | _ => false) && targets.eraseDups.length == targets.length

/-- Collect and validate all `requires` preconditions in `decls` against `baseTheory.defs`. -/
def validateIsarPreconds (tm : TModule) (proofFile : String) (baseTheory : HolTheory)
    (decls : List IsarDecl) : Except VerifyError (List FnPrecond) :=
  decls.foldlM (fun (acc : List FnPrecond) d =>
    match d with
    | .requiresDecl fnName params prop ln trapOnly =>
      if tm.layer != .core then
        .error { file := proofFile, line := ln
               , message := "`requires` preconditions are only supported on Layer 1 `core` modules (where caller precondition VCs are enforced)" }
      else if fnName == "main" then
        .error { file := proofFile, line := ln, message := "entry point `main` cannot carry an unproved `requires` precondition" }
      else if acc.any (fun p => p.fnName == fnName) then
        .error { file := proofFile, line := ln, message := s!"duplicate `requires` declaration for function `{fnName}`" }
      else
        match baseTheory.findDef fnName with
        | none =>
          .error { file := proofFile, line := ln, message := s!"`requires` refers to unknown function `{fnName}`" }
        | some fnDef0 =>
          let fnDef := { fnDef0 with params := if fnDef0.isContainerMaker then fnDef0.params.drop 1 else fnDef0.params }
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
          else if !sameUpToTypeVars (params.map Prod.snd) (fnDef.params.map Prod.snd) then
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
                .ok (acc ++ [{ fnName := fnName, trapOnly := trapOnly, params := params, prop := prop }])
    | _ => .ok acc) []

/-- `th` proves `goal` for arbitrary container identities (its free variables of type `identityTy`), so
    it holds for all of them. Quantifying them lets the theorem apply to other calls of the same maker. -/
def forAllIdentities (goal : HolTerm) (th : Thm) : Except String Thm := do
  let free <- freeVarTypesChecked 1024 goal
  let identities := (free.filter (fun (_, ty) => ty == identityTy)).map Prod.fst
  identities.eraseDups.foldlM (fun acc v => Thm.forallIntro v identityTy acc) th

/-- Execute all explicit `obligation`, `discharge_all`, and `theorem` proofs in `decls`
    through the LCF HOL kernel, stripping tainted definitions at each step. -/
def runIsarDecls (tm : TModule) (proofFile : String) (thy : HolTheory)
    (obligations : List ProofObligation) (upstreamThms : List (String × Thm))
    (decls : List IsarDecl) :
    Except VerifyError (List (String × Thm) × List (String × Thm) × List (String × Thm)) :=
  let thyAt (doneVCs : List (String × Thm)) : HolTheory :=
    stripTaintedTheory tm thy obligations doneVCs
  decls.foldlM
    (fun (state : List (String × Thm) × List (String × Thm) × List (String × Thm)) d =>
      let (doneVCs, doneThms, uThms) := state
      let availThms := doneThms ++ upstreamThms
      match d with
      | .requiresDecl _ _ _ _ _ => .ok state
      | .obligationDecl vcName pr ln =>
        if doneVCs.any (fun (n, _) => n == vcName) then
          .error { file := proofFile, line := ln, message := s!"duplicate `obligation` proof for `{vcName}`" }
        else
          match obligations.find? (fun vc => vc.name == vcName) with
          | none =>
            .error { file := proofFile, line := ln, message := s!"unknown obligation `{vcName}` in module `{tm.name}`" }
          | some vc => do
            let th <- checkIsarProof 128 proofFile (thyAt doneVCs) [] availThms pr vc.goal
            if !th.hyps.isEmpty || !alphaEq 1024 th.concl vc.goal then
              .error { file := proofFile, line := ln, message := s!"obligation `{vcName}` proof did not discharge exact goal" }
            else
              .ok (doneVCs ++ [(vcName, th)], doneThms ++ [(vcName, th)], uThms)
      | .dischargeAllDecl tac ln =>
        -- Even a vacuous discharge must not smuggle a placeholder into a build.
        if (match tac with | .hammer .. => true | _ => false) then
          .error { file := proofFile, line := ln, message := "unreplaced `discharge_all by hammer` placeholder (remove the directive if there are no obligations)" }
        else
        let orderedVCs :=
          obligations.filter (fun vc => vc.kind == "decreases")
          ++ obligations.filter (fun vc => vc.kind != "decreases")
        orderedVCs.foldlM
          (fun (stInner : List (String × Thm) × List (String × Thm) × List (String × Thm)) vc =>
            let (dVCs, dThms, uTs) := stInner
            if dVCs.any (fun (n, _) => n == vc.name) then .ok stInner
            else do
              let th <-
                match runTactic proofFile ln (thyAt dVCs) [] (dThms ++ upstreamThms) tac vc.goal with
                | .ok t => .ok t
                | .error e =>
                  .error { file := proofFile, line := ln
                         , message := s!"failed to discharge `{vc.name}` [{vc.kind}] at {tm.file}:{vc.span.startPos.line}:{vc.span.startPos.col}: {e.message}" }
              if !th.hyps.isEmpty || !alphaEq 1024 th.concl vc.goal then
                .error { file := proofFile, line := ln, message := s!"internal LCF check failed for `{vc.name}`" }
              else
                .ok (dVCs ++ [(vc.name, th)], dThms ++ [(vc.name, th)], uTs))
          state
      | .theoremDecl tname goal pr ln =>
        if doneThms.any (fun (n, _) => n == tname) then
          .error { file := proofFile, line := ln, message := s!"duplicate `theorem` name `{tname}`" }
        else do
          let th <- (checkIsarProof 128 proofFile (thyAt doneVCs) [] availThms pr goal).mapError fun e =>
            { e with message := s!"theorem `{tname}`: {e.message}" }
          if !th.hyps.isEmpty || !alphaEq 1024 th.concl goal then
            .error { file := proofFile, line := ln, message := s!"theorem `{tname}` proof did not discharge exact goal" }
          else
            match forAllIdentities goal th with
            | .error m => .error { file := proofFile, line := ln, message := m }
            | .ok closed => .ok (doneVCs, doneThms ++ [(tname, closed)], uThms ++ [(tname, closed)]))
    ([], [], [])

/-- Automatically discharge remaining routine Layer 1 `core` obligations through the LCF kernel
    (`arith` / `simp`, then checked range summaries) when `autoDischarge = true`. -/
def runAutoDischargeVCs (tm : TModule) (thy : HolTheory) (obligations : List ProofObligation)
    (autoDischarge : Bool) (init : List (String × Thm) × List (String × Thm))
    (summaries : List (String × Thm) := []) :
    Except VerifyError (List (String × Thm) × List (String × Thm)) :=
  if tm.layer == .core && autoDischarge then
    let thyAt (doneVCs : List (String × Thm)) : HolTheory :=
      stripTaintedTheory tm thy obligations doneVCs
    let orderedVCs :=
      obligations.filter (fun vc => vc.kind == "decreases")
      ++ obligations.filter (fun vc => vc.kind != "decreases")
    orderedVCs.foldlM
      (fun (stInner : List (String × Thm) × List (String × Thm)) vc =>
        let (dVCs, dThms) := stInner
        if dVCs.any (fun (n, _) => n == vc.name) then .ok stInner
        else
          let tryAuto : Except String Thm :=
            match tacticArith [] vc.goal with
            | .ok t => .ok t
            | .error _ =>
              let current := thyAt dVCs
              match tacticSimp current [] [] vc.goal with
              | .ok t => .ok t
              | .error _ => HolSteps.proveRange current summaries vc.goal
          match tryAuto with
          | .ok th =>
            if th.hyps.isEmpty && alphaEq 1024 th.concl vc.goal then
              .ok (dVCs ++ [(vc.name, th)], dThms ++ [(vc.name, th)])
            else .ok stInner
          | .error _ => .ok stInner)
      init
  else
    .ok init

/-- `base` was exported with the same module and options before the proof file could be
    parsed. Only changes to the active local preconditions can require a second export. -/
def exportWithPreconditions (tm : TModule) (opts : HolExportOpts) (base : HolModuleExport)
    (pcs : List FnPrecond) : Except String HolModuleExport :=
  if pcs.isEmpty then .ok base else exportModuleToHolWithOpts tm pcs opts

/-- In automatic mode a theorem may need a loop before the usual final VC pass.
    Prepend ordinary `by arith` declarations only for independently solvable,
    implicit termination checks. Explicit proofs retain their original order;
    the normal checker still checks every proof, with tainted definitions hidden. -/
def withEarlyTermination (auto : Bool) (vcs : List ProofObligation) (decls : List IsarDecl) : List IsarDecl :=
  if !auto || !decls.any (fun d => d matches .theoremDecl ..) ||
      decls.any (fun d => d matches .dischargeAllDecl ..) then decls
  else
    let explicit := decls.filterMap fun d => match d with
      | .obligationDecl name .. => some name
      | _ => none
    let early := vcs.filterMap fun vc => do
      guard (vc.kind == "decreases" && !explicit.contains vc.name)
      let _ <- (tacticArith [] vc.goal).toOption
      return IsarDecl.obligationDecl vc.name (.byTactic .arith 1) 1
    early ++ decls

/-- Display only. Keep the exact obligation name for an explicit proof. Distinguish
    *not established* from a witness of failure. The checker uses the original goal. -/
def missingObligation (tm : TModule) (vc : ProofObligation) : VerifyError :=
  let why := match vc.kind with
    | "int_overflow" => "the result fits its integer type"
    | "byte_overflow" => "the result fits in a Byte (0 to 255)"
    | "div_by_zero" => "the divisor is nonzero and the operation cannot overflow"
    | "float_finite" => "the floating-point operation is defined and finite"
    | "index_bounds" | "slice_bounds" => "the bounds are valid"
    | "handle_valid" => "the handle is valid"
    | "invalid_shift" => "the shift count is in range"
    | "decreases" => "the recursion measure decreases within its domain"
    | "assertion" => "the assertion holds"
    | k => if k.startsWith "precondition_" then "the call satisfies its precondition" else "this check holds"
  let fields := tm.records.map fun r => (holQualifiedName r.name, r.fields.map Prod.fst)
  let render (t : HolTerm) := t.renderWithFields fields
  let rec explain (goal : HolTerm) (givens : List String) :=
    match goal with
    | .forall _ _ body => explain body givens
    | .imp hyp body => explain body (render hyp :: givens)
    | rest =>
      let shown := (givens.take 8).reverse
      let more := if givens.length > 8 then s!"\n    … {givens.length - 8} earlier assumptions" else ""
      let context := if shown.isEmpty then "" else
        "\n  Known on this path:" ++ more ++ String.join (shown.map ("\n    " ++ ·))
      s!"  Required: {render rest}{context}"
  { file := tm.file, line := vc.span.startPos.line, column := vc.span.startPos.col
    message := s!"cannot establish that {why} in `{vc.fnName}`.\n{explain vc.goal []}\n  undischarged Layer 1 `core` proof obligation `{vc.name}` [{vc.kind}]" }

/-- End-to-end modular Stage 8 verification for one module in topological DAG order:
    - Enforces strict `requires` boundary on Layer 2 (`format`) and Layer 3 (`shell`) modules.
    - Supports `noTrapsInCore = false` (default: zero auto trap VCs; checks `requires` + explicit `.hol` theorems)
      and `noTrapsInCore = true` (exhaustive `core` trap VCs, automatically discharging routine obligations
      inside the LCF HOL kernel and failing on any remaining unproven trap site).
    - Exports a bottom-up `VerifiedInterface` respecting opaque exports for downstream modules. -/
def verifyModuleBody (tm : TModule) (proofFile? : Option String) (proofSrc? : Option String)
    (noTrapsInCore : Bool := false) (upstreamIfaces : List VerifiedInterface := [])
    (checkExplicitDecreases : Bool := true) (autoDischarge : Bool := false) :
    Except VerifyError (VerifiedModuleReport × VerifiedInterface) := do
  let upstreamPreconds : List (String × FnPrecond) := activePreconds noTrapsInCore upstreamIfaces
  let upstreamVerifiedFns : List String :=
    upstreamIfaces.flatMap (·.exportedFns)
  let upstreamDefs : List HolFnDef :=
    upstreamIfaces.flatMap (·.exposedDefs)
  let upstreamOpaqueStubs : List HolFnDef :=
    upstreamIfaces.flatMap (·.opaqueSigStubs)
  let upstreamThms : List (String × Thm) :=
    upstreamIfaces.flatMap (·.theorems)
  let upstreamMakers : List String :=
    upstreamIfaces.flatMap (·.containerMakers)
  let ownMakers : List String := tm.ownContainerMakers upstreamMakers

  -- Strict `requires` boundary on unverified Layer 2 (`format`) and Layer 3 (`shell`) modules!
  if tm.layer == .format || tm.layer == .shell then
    if let some (reqFn, sp) := findRequiresBoundaryViolation tm (activePreconds false upstreamIfaces) then
      throw { file := tm.file, line := sp.startPos.line
            , message := s!"unverified `{tm.layer.name}` module `{tm.name}` cannot call `requires`-guarded `core` function `{reqFn}` (wrap it in a precondition-free `core` entry point)" }
  -- Layer 3 (`shell`) and Layer 4 (`ffi`) do not run HOL export; once `requires` boundary passes, done!
  if tm.layer == .shell || tm.layer == .ffi then
    if let some pf := proofFile? then
      throw { file := pf, line := 1, message := s!"proof files are only supported for `core` and `format` modules (got `{tm.layer.name}` module `{tm.name}`)" }
    let rep : VerifiedModuleReport :=
      { moduleName := tm.name, layer := tm.layer, obligationsTotal := 0, obligationsProved := 0, theoremsProved := [] }
    let iface : VerifiedInterface :=
      { moduleName := tm.name, layer := tm.layer, exportedFns := [], exposedDefs := [], preconds := [], theorems := []
      , containerMakers := ownMakers }
    return (rep, iface)

  -- Layer 2 (`format`) without a proof file: boundary already checked, return empty interface.
  if tm.layer == .format && proofSrc?.isNone then
    let rep : VerifiedModuleReport :=
      { moduleName := tm.name, layer := tm.layer, obligationsTotal := 0, obligationsProved := 0, theoremsProved := [] }
    let iface : VerifiedInterface :=
      { moduleName := tm.name, layer := tm.layer, exportedFns := [], exposedDefs := [], preconds := [], theorems := []
      , containerMakers := ownMakers }
    return (rep, iface)

  let hasProofFile := proofSrc?.isSome
  let proofFile := proofFile?.getD tm.file
  let optsBase : HolExportOpts :=
    { emitTrapVcs := noTrapsInCore
    , emitDecreasesVcs := noTrapsInCore || (hasProofFile && checkExplicitDecreases)
    , upstreamPreconds := upstreamPreconds
    , upstreamVerifiedFns := upstreamVerifiedFns
    , upstreamMakers := upstreamMakers }

  -- First pass: export theory (without local preconditions yet) + merge upstream `exposedDefs` for parser.
  let baseExport <-
    match exportModuleToHolWithOpts tm [] optsBase with
    | .ok exp => .ok exp
    | .error msg => .error { file := tm.file, line := 1, message := msg }
  let parseThy : HolTheory :=
    { baseExport.theory with defs := baseExport.theory.defs ++ upstreamDefs ++ upstreamOpaqueStubs }
  let isar <-
    match proofSrc? with
    | some pSrc => do
      let parsed <- parseIsarFile proofFile parseThy pSrc
      if parsed.moduleName != tm.name then
        throw { file := proofFile, line := 1
              , message := s!"proof module header `{parsed.moduleName}` does not match Xylem module `{tm.name}`" }
      pure parsed
    | none => pure { moduleName := tm.name, decls := [] : IsarFile }

  -- Collect and validate all `requires` preconditions against `baseExport.theory.defs`.
  let allPreconds <- validateIsarPreconds tm proofFile baseExport.theory isar.decls
  let preconds := allPreconds.filter (fun pc => noTrapsInCore || !pc.trapOnly)

  -- Reuse the first pass when there are no active local preconditions.
  let fullExport <-
    match exportWithPreconditions tm optsBase baseExport preconds with
    | .ok exp => .ok (exp.forProofs tm optsBase allPreconds isar.decls upstreamDefs upstreamThms)
    | .error msg => .error { file := tm.file, line := 1, message := msg }
  let thy : HolTheory :=
    { fullExport.theory with defs := fullExport.proofTheory.defs ++ upstreamDefs }

  -- Execute all explicit `obligation`, `discharge_all`, and `theorem` proofs through the LCF kernel!
  let decls := withEarlyTermination (noTrapsInCore && autoDischarge) fullExport.obligations isar.decls
  let (dischargedVCs0, allProvedThms, userTheorems) <-
    runIsarDecls tm proofFile thy fullExport.obligations upstreamThms decls

  -- Under opt-in `[verify] no_traps_in_core = true` (when `autoDischarge = true`),
  -- automatically prove routine trap/decreases/precondition obligations inside the LCF HOL kernel (`arith` / `simp`).
  let (dischargedVCs, finalProvedThms) <-
    runAutoDischargeVCs tm thy fullExport.obligations autoDischarge (dischargedVCs0, allProvedThms)
      (userTheorems ++ upstreamThms)

  -- Enforce completeness for Layer 1 (`core`): EVERY generated VC MUST be discharged!
  if tm.layer == .core then
    match fullExport.obligations.find? (fun vc => !(dischargedVCs.any (fun (n, _) => n == vc.name))) with
    | some missing =>
      throw (missingObligation tm missing)
    | none => pure ()

  let iface0 <- buildVerifiedInterface tm fullExport.theory allPreconds userTheorems
  let limited := fullExport.publish iface0
  let iface := { limited with containerMakers := ownMakers }
  let rep : VerifiedModuleReport :=
    { moduleName := tm.name
    , layer := tm.layer
    , obligationsTotal := fullExport.obligations.length
    , obligationsProved := dischargedVCs.length
    , theoremsProved := finalProvedThms }
  return (rep, iface)

/-! ### Judging trap-freedom function by function

`no_traps_in_core` promises that no `core` code of a project can trap. Its own modules must prove every
trap check. Library modules cannot yet, so instead each library function is judged, and strict code may
only call the ones that are proven. -/

structure TrapChecks where
  total : Nat
  unresolved : List ProofObligation
  /-- Signature information for diagnostics only, and only if the declared proofs checked.
      A named strict obligation may not even exist in the relaxed set of obligations. -/
  checkedSignatures : Option (HolTheory × List FnPrecond)
  deriving Repr

/-- Trap checks of `tm` that neither its proof file nor the automatic prover settles. With
    `unknownCallbacks`, nothing is assumed about functions the module is handed. -/
def collectTrapChecks (tm : TModule) (proofFile : String) (proofSrc? : Option String)
    (upstreamIfaces : List VerifiedInterface) (unknownCallbacks : Bool) : Except String TrapChecks := do
  let opts : HolExportOpts :=
    { emitTrapVcs := true, emitDecreasesVcs := true
    , upstreamPreconds := activePreconds true upstreamIfaces
    , upstreamVerifiedFns := upstreamIfaces.flatMap (·.exportedFns)
    , upstreamMakers := upstreamIfaces.flatMap (·.containerMakers)
    , unknownCallbacks := unknownCallbacks }
  let upstreamDefs := upstreamIfaces.flatMap (·.exposedDefs)
  let base <- exportModuleToHolWithOpts tm [] opts
  let decls <-
    match proofSrc? with
    | none => pure []
    | some src => do
      let parseThy := { base.theory with
        defs := base.theory.defs ++ upstreamDefs ++ upstreamIfaces.flatMap (·.opaqueSigStubs) }
      let parsed <- (parseIsarFile proofFile parseThy src).mapError (·.message)
      if parsed.moduleName != tm.name then throw s!"proof module header does not match `{tm.name}`"
      pure parsed.decls
  let preconds <- (validateIsarPreconds tm proofFile base.theory decls).mapError (·.message)
  let full <- exportWithPreconditions tm opts base preconds
  let thy : HolTheory := { full.theory with defs := full.proofTheory.defs ++ upstreamDefs }
  let decls := withEarlyTermination true full.obligations decls
  -- Proofs written for the ordinary checks need not fit the `unknownCallbacks` ones.
  let (start, signatures, summaries) :=
    match runIsarDecls tm proofFile thy full.obligations (upstreamIfaces.flatMap (·.theorems)) decls with
    | .ok (vcs, thms, user) => ((vcs, thms), some (full.theory, preconds), user ++ upstreamIfaces.flatMap VerifiedInterface.theorems)
    | .error _ => (([], []), none, [])
  let (done, _) <- (runAutoDischargeVCs tm thy full.obligations true start summaries).mapError (·.message)
  return { total := full.obligations.length, checkedSignatures := signatures
         , unresolved := full.obligations.filter (fun vc => !done.any (fun (n, _) => n == vc.name)) }

def openTrapChecks (tm : TModule) (proofFile : String) (proofSrc? : Option String)
    (upstreamIfaces : List VerifiedInterface) (unknownCallbacks : Bool) : Except String (List ProofObligation) :=
  (collectTrapChecks tm proofFile proofSrc? upstreamIfaces unknownCallbacks).map (·.unresolved)

/-- First function in `names` that `f` mentions. -/
def TFn.firstMention? (f : TFn) (names : List String) : Option (String × Span) :=
  findRequiresBoundaryViolationExpr f.span
    (names.map fun n => (n, { fnName := n, params := [], prop := .boolLit true })) 512 f.body

/-- Functions of `tm` with an open check of their own or reached through a call, each with the reason.
    `upstreamBad` lists the imported functions that are not good enough. -/
def trapFailures (tm : TModule) (openChecks : Except String (List ProofObligation))
    (upstreamBad : List (String × TrapBlocker)) : List (String × TrapBlocker) :=
  match openChecks with
  | .error msg => tm.functions.map fun f => (f.name, .other msg)
  | .ok vcs =>
    let own : List (String × TrapBlocker) := tm.functions.filterMap fun f =>
      (vcs.find? (fun vc => vc.fnName == f.displayName)).map fun vc =>
        (f.name, .check tm.file vc.span.startPos vc.fnName vc.kind)
    let step (bad : List (String × TrapBlocker)) : List (String × TrapBlocker) :=
      tm.functions.foldl (fun bad f =>
        if bad.any (·.1 == f.name) then bad
        else
          match f.firstMention? (bad.map Prod.fst) with
          | none => bad
          | some (callee, _) =>
            (f.name, ((bad.find? (·.1 == callee)).map Prod.snd).getD (.other "it has not been checked")) :: bad) bad
    let rec grow : Nat -> List (String × TrapBlocker) -> List (String × TrapBlocker)
      | 0, bad => bad
      | n + 1, bad =>
        let next := step bad
        if next.length == bad.length then bad else grow n next
    let ownNames := tm.functions.map (·.name)
    (grow (tm.functions.length + 1) (own ++ upstreamBad)).filter (fun (n, _) => ownNames.contains n)

/-- Exported functions of imported `core` modules that fail `good`, with the reason. -/
def upstreamFailures (upstreamIfaces : List VerifiedInterface) (good : TrapStatus -> List String) :
    List (String × TrapBlocker) :=
  (upstreamIfaces.filter (·.layer == .core)).flatMap fun i =>
    match i.trapStatus? with
    | none => i.exportedFns.map (fun n => (n, .other "it has not been checked"))
    | some st =>
      (i.exportedFns.filter (fun n => !(good st).contains n)).map fun n =>
        (n, ((st.unproven.find? (·.1 == n)).map Prod.snd).getD
          (.other "it relies on the functions it is given returning the same result every time"))

/-- Finish the callback check given the first pass's failures. Coverage also uses this after
    collecting the individual obligations in a module that failed strict verification. -/
def finishTrapAnalysis (tm : TModule) (proofFile : String) (proofSrc? : Option String)
    (upstreamIfaces : List VerifiedInterface) (unproven : List (String × TrapBlocker)) : TrapStatus :=
  let proven := (tm.functions.map (·.name)).filter (fun n => !unproven.any (·.1 == n))
  -- Generic code cannot call a value whose type is a variable, so only visible function types count.
  let givenFunctions := (tm.functions.filter fun f =>
    f.params.any (fun (_, ty) => tm.mayHoldFunction false 64 [] ty)).map (·.name)
  let fragile :=
    if (proven.filter givenFunctions.contains).isEmpty then []
    else trapFailures tm (openTrapChecks tm proofFile proofSrc? upstreamIfaces true)
      (upstreamFailures upstreamIfaces (·.survivesAny))
  { proven := proven
  , survivesAny := proven.filter (fun n => !(givenFunctions.contains n && fragile.any (·.1 == n)))
  , unproven := unproven }

/-- Judge every function of the `core` module `tm`. `verified` says that all its checks are already proved. -/
def analyzeTrapSafety (tm : TModule) (proofFile? : Option String) (proofSrc? : Option String)
    (upstreamIfaces : List VerifiedInterface) (verified : Bool) : TrapStatus :=
  let proofFile := proofFile?.getD tm.file
  let unproven :=
    if verified then []
    else trapFailures tm (openTrapChecks tm proofFile proofSrc? upstreamIfaces false)
      (upstreamFailures upstreamIfaces (·.proven))
  finishTrapAnalysis tm proofFile proofSrc? upstreamIfaces unproven

/-- `Std.Int.abs` for the canonical name of `abs` exported by one of `ifaces`. -/
def surfaceName (ifaces : List VerifiedInterface) (canon : String) : String :=
  match ifaces.find? (·.exportedFns.contains canon) with
  | some i => s!"{i.moduleName}.{stripCanonPrefix canon}"
  | none => stripCanonPrefix canon

/-- Under `no_traps_in_core`: a `core` module may only call imported functions that are proven not to trap.
    And if the trap checks of a function assumed that the functions it is given return the same result
    every time, nothing may hand it one that does not. `ownSurvivors` are the functions of `tm` that
    cope with any. -/
def checkStrictCalls (tm : TModule) (noTrapsInCore : Bool) (upstreamIfaces : List VerifiedInterface)
    (ownSurvivors : List String) : Except VerifyError Unit :=
  if !noTrapsInCore then .ok ()
  else
    let fail (sp : Span) (msg : String) : Except VerifyError Unit :=
      .error { file := tm.file, line := sp.startPos.line, column := sp.startPos.col, message := msg }
    let unproven := upstreamFailures upstreamIfaces (·.proven)
    let badCall? :=
      if tm.layer != .core then none
      else tm.functions.findSome? (fun f => f.firstMention? (unproven.map Prod.fst))
    match badCall? with
    | some (callee, sp) =>
      let reason := ((unproven.find? (·.1 == callee)).map (toString ∘ Prod.snd)).getD ""
      fail sp s!"`no_traps_in_core` does not allow `{surfaceName upstreamIfaces callee}` here, because it is not proven to be free of traps yet ({reason})"
    | none =>
      let marked := tm.withContainerMakers (upstreamIfaces.flatMap (·.containerMakers))
      let fragile := (upstreamFailures upstreamIfaces (·.survivesAny)).map Prod.fst
      let handoff? :=
        if tm.layer == .core then
          -- A `core` function that passes on what it is given is itself judged by `analyzeTrapSafety`.
          let coreFns := (upstreamIfaces.filter (·.layer == .core)).flatMap (·.exportedFns)
          marked.findMakerValue (fun callee =>
            ownSurvivors.contains callee || (coreFns.contains callee && !fragile.contains callee))
        else
          -- An unproven function promises nothing here, so there is nothing to break.
          let promised := fragile.filter (fun n => !unproven.any (·.1 == n))
          if promised.isEmpty then none
          else marked.functions.findSome? (fun f => f.body.unsteadyHandoff marked promised f.span 512)
      match handoff? with
      | some sp => fail sp strictMakerValueMessage
      | none => .ok ()

/-- The `ownSurvivors` that `checkStrictCalls` needs, computed only if `tm` hands out such a function. -/
def strictSurvivors (tm : TModule) (proofFile? proofSrc? : Option String) (noTrapsInCore : Bool)
    (upstreamIfaces : List VerifiedInterface) : List String :=
  let marked := tm.withContainerMakers (upstreamIfaces.flatMap (·.containerMakers))
  if noTrapsInCore && tm.layer == .core && (marked.findMakerValue (fun _ => false)).isSome then
    (analyzeTrapSafety tm proofFile? proofSrc? upstreamIfaces true).survivesAny
  else []

/-- `verifyModuleBody` behind `checkStrictCalls`. -/
def verifyModuleWithInterface (tm : TModule) (proofFile? : Option String) (proofSrc? : Option String)
    (noTrapsInCore : Bool := false) (upstreamIfaces : List VerifiedInterface := [])
    (checkExplicitDecreases : Bool := true) (autoDischarge : Bool := false) :
    Except VerifyError (VerifiedModuleReport × VerifiedInterface) :=
  match checkStrictCalls tm noTrapsInCore upstreamIfaces
      (strictSurvivors tm proofFile? proofSrc? noTrapsInCore upstreamIfaces) with
  | .error e => .error e
  | .ok () => verifyModuleBody tm proofFile? proofSrc? noTrapsInCore upstreamIfaces checkExplicitDecreases autoDischarge

/-- Single-module Layer 1 (`core`) / optional Layer 2 (`format`) formal verification entry point. -/
def verifyModuleWithProof (tm : TModule) (proofFile : String) (proofSrc : String)
    (noTrapsInCore : Bool := true) :
    Except VerifyError VerifiedModuleReport := do
  let (rep, _) <- verifyModuleWithInterface tm (some proofFile) (some proofSrc) noTrapsInCore [] true
  return rep

/-! ### 5. Pure Hammer Target Extractor (extracts `by hammer` goals & undischarged VCs for Layer 3) -/

structure HammerTarget where
  name : String
  kind : String -- "theorem" | "obligation" | "subgoal" | "discharge_all"
  /-- A terminal `by` takes steps, not another bare `proof ... qed`. The parser
      records whether a sibling case follows, ignoring comments and layout. -/
  stepBeforeCase? : Option Bool := none
  /-- Imported opaque signatures may occur in `show` and `have` statements,
      but never in the set of definitions available to tactics or solvers. -/
  opaqueSignatures : List HolFnDef := []
  /-- Character range of `by ... hammer`, or of the entire `discharge_all` directive.
      No range means an implicit obligation that needs a new declaration. -/
  edit? : Option (Nat × Nat) := none
  file : String
  line : Nat
  theory : HolTheory
  hyps : List (String × HolTerm)
  provedThms : List (String × Thm)
  goal : HolTerm
  deriving Repr

private def checkHammerScript (target : HammerTarget) (text : String) : Except String Thm := do
  let toks <- (lexIsar text).mapError (·.message)
  let env <- checkConsistentVarTypes 1024 (target.goal :: target.hyps.map Prod.snd)
  let st := proofStart target.file target.theory toks
  let parseThy := { target.theory with defs := target.theory.defs ++ target.opaqueSignatures }
  let (pr, rest) <- (parseIsarProof 64 parseThy env st).mapError (·.message)
  if rest.peek.kind != .eof then throw "unexpected text after suggested proof"
  (checkIsarProof 128 target.file target.theory target.hyps target.provedThms pr target.goal).mapError (·.message)

/-- Parse a complete `by ...` or `proof ... qed` in the original local context.
    This is the ordinary Isar checker; no search or solver runs during replay. -/
def replayHammerProof (target : HammerTarget) (text : String) : Except String Thm :=
  match checkHammerScript target text with
  | .error e => .error e
  | .ok th =>
    if alphaEq 1024 th.concl target.goal && th.hyps.all (fun h => target.hyps.any (fun (_, p) => alphaEq 1024 h p)) then
      .ok th
    else .error "replayed proof did not prove the exact goal in context"

def replayHammerTactic (target : HammerTarget) (text : String) : Except String Thm :=
  replayHammerProof target ("by " ++ text)

mutual
  private def collectProofHammerTargets (fuel : Nat) (file : String) (baseName : String) (kind : String)
      (thy : HolTheory) (namedHyps : List (String × HolTerm)) (provedThms : List (String × Thm))
      (pr : IsarProof) (goal : HolTerm) : List HammerTarget :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match pr with
      | .byTactic (.hammer start stop) ln =>
        [{ name := baseName, kind := kind, file := file, line := ln, edit? := some (start, stop)
         , theory := thy, hyps := namedHyps, provedThms := provedThms, goal := goal }]
      | .byTactic _ _ => []
      | .block steps _ =>
        -- A nested proof is never a declaration, even with an empty
        -- context (e.g. after `fix`). It cannot become a batch premise.
        collectStepHammerTargets fuel' file baseName "subgoal" thy namedHyps provedThms steps goal

  private def collectStepHammerTargets (fuel : Nat) (file : String) (baseName : String) (kind : String)
      (thy : HolTheory) (namedHyps : List (String × HolTerm)) (provedThms : List (String × Thm))
      (steps : List IsarStep) (goal : HolTerm) : List HammerTarget :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match steps with
      | [] => []
      | step :: rest =>
        match step with
        | .fix vName vTy _ =>
          match goal with
          | .forall origV origTy body =>
            if origTy != vTy then []
            else
              let instBody :=
                if origV == vName then body
                else match substTermChecked 1024 origV (.var vName vTy) body with | .ok b => b | .error _ => body
              collectStepHammerTargets fuel' file baseName kind thy namedHyps provedThms rest instBody
          | _ => []
        | .assume hName prop _ =>
          match goal with
          | .imp ant con =>
            if alphaEq 1024 ant prop then
              collectStepHammerTargets fuel' file baseName kind thy (namedHyps ++ [(hName, ant)]) provedThms rest con
            else []
          | _ => []
        | .haveStep hName prop subPr _ =>
          let fromHave := collectProofHammerTargets fuel' file s!"{baseName}.{hName}" "subgoal" thy namedHyps provedThms subPr prop
          fromHave ++ collectStepHammerTargets fuel' file baseName kind thy (namedHyps ++ [(hName, prop)]) provedThms rest goal
        | .unfold fnNames _ =>
          let gNext :=
            match unfoldTermWithProof 32 thy fnNames goal >>= fun (g1, _) => reduceTermWithProof 32 thy g1 with
            | .ok (g2, _) => g2
            | .error _ => goal
          collectStepHammerTargets fuel' file baseName kind thy namedHyps provedThms rest gNext
        | .rewriteStep names _ =>
          let gNext :=
            match partitionPremises file 1 thy namedHyps provedThms names with
            | .ok (_, thms) =>
              match rewriteGoalStep thy thms (namedHyps.map Prod.snd) goal with
              | .ok (g2, _) => g2
              | .error _ => goal
            | .error _ => goal
          collectStepHammerTargets fuel' file baseName kind thy namedHyps provedThms rest gNext
        | .obtainStep _ _ hName prop _ _ =>
          collectStepHammerTargets fuel' file baseName kind thy (namedHyps ++ [(hName, prop)]) provedThms rest goal
        | .cases cond onT onF _ =>
          collectStepHammerTargets fuel' file s!"{baseName}.True" "subgoal" thy (namedHyps ++ [("_caseT", cond)]) provedThms onT goal
          ++ collectStepHammerTargets fuel' file s!"{baseName}.False" "subgoal" thy (namedHyps ++ [("_caseF", .not cond)]) provedThms onF goal
        | .casesOrStep hName lName lSteps rName rSteps _ =>
          let orForm? : Option HolTerm :=
            match namedHyps.find? (fun (p : String × HolTerm) => p.1 == hName) with
            | some (_, h) => some h
            | none =>
              match provedThms.find? (fun (p : String × Thm) => p.1 == hName) with
              | some (_, th) => some th.concl
              | none => none
          match orForm? with
          | some (.or p q) =>
            collectStepHammerTargets fuel' file s!"{baseName}.Left" "subgoal" thy (namedHyps ++ [(lName, p)]) provedThms lSteps goal
            ++ collectStepHammerTargets fuel' file s!"{baseName}.Right" "subgoal" thy (namedHyps ++ [(rName, q)]) provedThms rSteps goal
          | _ => []
        | .induction vName branches _ =>
          match ((generalizeOver? vName goal).map Prod.snd).getD goal with
          | .forall origV (.adt adtName adtArgs) body =>
            let adtTy := HolTy.adt adtName adtArgs
            let body' :=
              if origV == vName then body
              else match substTermChecked 1024 origV (.var vName adtTy) body with | .ok b => b | .error _ => body
            branches.flatMap fun (cname, cParams, bSteps) =>
              match inductionCaseGoal vName adtName adtArgs body' cname cParams with
              | .error _ => []
              | .ok (brGoal, indHyps) =>
                collectStepHammerTargets fuel' file s!"{baseName}.{cname}" "subgoal" thy (namedHyps ++ indHyps) provedThms bSteps brGoal
          | _ => []
        | .intInductionStep vName baseTerm ihName bSteps _ =>
          match goal with
          | .forall origV .int (.imp (.le _ _) body) =>
            let body' :=
              if origV == vName then body
              else match substTermChecked 1024 origV (.var vName .int) body with | .ok b => b | .error _ => body
            match intInductionStep vName ihName baseTerm body' namedHyps with
            | .ok hs => collectStepHammerTargets fuel' file s!"{baseName}.step" "subgoal" thy hs provedThms bSteps body'
            | .error _ => []
          | _ => []
        | .showStep target pr _ =>
          collectProofHammerTargets fuel' file baseName kind thy namedHyps provedThms pr target
        | .finishBy (.hammer start stop) ln beforeCase =>
          [{ stepBeforeCase? := some beforeCase, name := baseName, kind := kind, file := file, line := ln, edit? := some (start, stop)
           , theory := thy, hyps := namedHyps, provedThms := provedThms, goal := goal }]
        | .finishBy .. => []
end

/-- Extract every `by hammer` placeholder (and any undischarged Layer 1 `core` obligation when
    `noTrapsInCore = true`) along with its exact LCF `HolTheory`, hypotheses, and previously proved
    theorems so Layer 3 `xylem hammer` can run external solvers and replay premises through `HolKernel`. -/
def collectHammerTargets (tm : TModule) (proofFile? : Option String) (proofSrc? : Option String)
    (noTrapsInCore : Bool := false) (upstreamIfaces : List VerifiedInterface := [])
    (checkExplicitDecreases := true) (autoDischarge := true) :
    Except VerifyError (List HammerTarget) := do
  if tm.layer == .shell || tm.layer == .ffi then return []
  let upstreamPreconds := activePreconds noTrapsInCore upstreamIfaces
  let upstreamVerifiedFns := upstreamIfaces.flatMap (·.exportedFns)
  let upstreamDefs := upstreamIfaces.flatMap (·.exposedDefs)
  let upstreamOpaqueStubs := upstreamIfaces.flatMap (·.opaqueSigStubs)
  let upstreamThms := upstreamIfaces.flatMap (·.theorems)
  let proofFile := proofFile?.getD tm.file
  let optsBase : HolExportOpts :=
    { emitTrapVcs := noTrapsInCore
    , emitDecreasesVcs := noTrapsInCore || (proofSrc?.isSome && checkExplicitDecreases)
    , upstreamPreconds := upstreamPreconds
    , upstreamVerifiedFns := upstreamVerifiedFns
    , upstreamMakers := upstreamIfaces.flatMap (·.containerMakers) }
  let baseExport <-
    match exportModuleToHolWithOpts tm [] optsBase with
    | .ok exp => .ok exp
    | .error msg => .error { file := tm.file, line := 1, message := msg }
  let parseThy : HolTheory :=
    { baseExport.theory with defs := baseExport.theory.defs ++ upstreamDefs ++ upstreamOpaqueStubs }
  let isar <-
    match proofSrc? with
    | some pSrc => parseIsarFile proofFile parseThy pSrc
    | none => pure { moduleName := tm.name, decls := [] : IsarFile }
  if isar.moduleName != tm.name then
    throw { file := proofFile, line := 1, message := s!"proof module header `{isar.moduleName}` does not match Xylem module `{tm.name}`" }
  let allPreconds <- validateIsarPreconds tm proofFile baseExport.theory isar.decls
  let preconds := allPreconds.filter (fun pc => noTrapsInCore || !pc.trapOnly)
  let fullExport <-
    match exportWithPreconditions tm optsBase baseExport preconds with
    | .ok exp => .ok (exp.forProofs tm optsBase allPreconds isar.decls upstreamDefs upstreamThms)
    | .error msg => .error { file := tm.file, line := 1, message := msg }
  let fullThy : HolTheory := { fullExport.theory with defs := fullExport.proofTheory.defs ++ upstreamDefs }
  let obligations := fullExport.obligations.filter (·.kind == "decreases") ++ fullExport.obligations.filter (·.kind != "decreases")
  -- Distinguish a VC covered by an explicit proof from one already certified.
  -- A later directive may depend on a still-open placeholder. Never append a
  -- duplicate obligation for it, or use it to justify unfolding a definition.
  let decls := withEarlyTermination (noTrapsInCore && autoDischarge) fullExport.obligations isar.decls
  let (targets, covered, doneVCs, doneThms) :=
    decls.foldl
      (fun (st : List HammerTarget × List String × List (String × Thm) × List (String × Thm)) d =>
        let (accT, written, dVCs, dThms) := st
        let thy := stripTaintedTheory tm fullThy obligations dVCs
        let availThms := dThms ++ upstreamThms
        match d with
        | .requiresDecl _ _ _ _ _ => st
        | .obligationDecl vcName pr _ =>
          match fullExport.obligations.find? (fun vc => vc.name == vcName) with
          | none => st
          | some vc =>
            let hts := collectProofHammerTargets 64 proofFile vcName "obligation" thy [] availThms pr vc.goal
            let reserved := vcName :: written
            if !hts.isEmpty then (accT ++ hts, reserved, dVCs, dThms)
            else
              match checkIsarProof 128 proofFile thy [] availThms pr vc.goal with
              | .ok th => (accT, reserved, (vcName, th) :: dVCs, dThms ++ [(vcName, th)])
              | .error _ => (accT, reserved, dVCs, dThms)
        | .dischargeAllDecl (.hammer start stop) ln =>
          let rem := obligations.filter (fun vc => !written.contains vc.name)
          let hts := rem.map fun vc =>
            { name := vc.name, kind := "discharge_all", file := proofFile, line := ln, edit? := some (start, stop)
            , theory := thy, hyps := [], provedThms := availThms, goal := vc.goal }
          (accT ++ hts, written ++ rem.map (·.name), dVCs, dThms)
        | .dischargeAllDecl tac ln =>
          obligations.foldl (fun (aT, reserved, dv, dt) vc =>
            if reserved.contains vc.name then (aT, reserved, dv, dt)
            else
              let thyAt := stripTaintedTheory tm fullThy obligations dv
              match runTactic proofFile ln thyAt [] (dt ++ upstreamThms) tac vc.goal with
              | .ok th => (aT, vc.name :: reserved, (vc.name, th) :: dv, dt ++ [(vc.name, th)])
              | .error _ => (aT, vc.name :: reserved, dv, dt)) st
        | .theoremDecl tname goal pr _ =>
          let hts := collectProofHammerTargets 64 proofFile tname "theorem" thy [] availThms pr goal
          if !hts.isEmpty then (accT ++ hts, written, dVCs, dThms)
          else
            match checkIsarProof 128 proofFile thy [] availThms pr goal with
            | .ok th => (accT, written, dVCs, dThms ++ [(tname, th)])
            | .error _ => st)
      ([], [], [], [])
  -- Do not suggest writing out obligations the normal verifier already handles.
  let (autoVCs, _) <- runAutoDischargeVCs tm fullThy obligations (noTrapsInCore && autoDischarge)
    (doneVCs, doneThms) (doneThms ++ upstreamThms)
  let thy := stripTaintedTheory tm fullThy obligations doneVCs
  let missingVCs : List HammerTarget :=
    if tm.layer == .core && noTrapsInCore then
      obligations.filterMap fun vc =>
        if covered.contains vc.name || autoVCs.any (·.1 == vc.name) then none
        else some { name := vc.name, kind := "obligation", file := tm.file, line := vc.span.startPos.line
                  , theory := thy, hyps := [], provedThms := doneThms ++ upstreamThms, goal := vc.goal }
    else []
  return (targets ++ missingVCs).map fun t => { t with opaqueSignatures := upstreamOpaqueStubs }

end Xylem.Core
