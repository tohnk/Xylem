import Xylem.Core.Ast

namespace Xylem.Core

/-!
Luc Maranget's pattern-match exhaustiveness & redundancy algorithm (2007)
plus concrete missing-pattern witness generation.
Pure, total (explicit fuel; zero `partial`), operating over arbitrary nested
ADTs, nominal records, tuples, Bool, Unit, Int, Char, Byte, and wildcards.
-/

/-- Constructor head in Maranget's pattern matrix. -/
inductive MCtor where
  | boolLit (b : Bool)
  | intLit (n : Int)
  | charLit (c : Char)
  | unitLit
  | tuple (arity : Nat)
  | adtCtor (name : String) (arity : Nat)
  | recordCtor (typeName : String) (fieldNames : List String)
  deriving Repr, BEq, DecidableEq

def MCtor.arity : MCtor -> Nat
  | .boolLit _ => 0
  | .intLit _ => 0
  | .charLit _ => 0
  | .unitLit => 0
  | .tuple n => n
  | .adtCtor _ n => n
  | .recordCtor _ fs => fs.length

/-- Normalized Maranget pattern (variables and `_` collapse to `wild`). -/
inductive MPat where
  | wild
  | con (head : MCtor) (args : List MPat)
  deriving Repr, BEq

/-- Complete constructor signature for a column type. -/
inductive CtorSig where
  | finite (ctors : List MCtor)
  | infinite
  deriving Repr, BEq

/-- Abstract type key passed to the signature oracle during Maranget checking. -/
inductive MColTy where
  | bool
  | unit
  | int
  | char
  | byte
  | float
  | tuple (elems : List MColTy)
  | nominal (name : String) (args : List MColTy)
  | other
  deriving Repr, BEq

structure MarangetOracle where
  /-- Returns the complete constructor signature for a column type. -/
  sigOf : MColTy -> CtorSig
  /-- Returns the argument column types for a given constructor applied to a column type. -/
  argTysOf : MColTy -> MCtor -> List MColTy

def replicateWild (n : Nat) : List MPat :=
  List.replicate n MPat.wild

/-- Specialize a single matrix row against constructor `c` of arity `a`. -/
def specializeRow (c : MCtor) : List MPat -> Option (List MPat)
  | [] => none
  | .wild :: rest => some (replicateWild c.arity ++ rest)
  | .con h args :: rest =>
    if h == c then some (args ++ rest) else none

def specializeMatrix (c : MCtor) (mat : List (List MPat)) : List (List MPat) :=
  mat.filterMap (specializeRow c)

/-- Default matrix `D(P)`: keeps rows whose first column is a wildcard. -/
def defaultMatrix (mat : List (List MPat)) : List (List MPat) :=
  mat.filterMap fun row =>
    match row with
    | .wild :: rest => some rest
    | _ => none

/-- Distinct root constructors appearing in column 0 of `mat`. -/
def headCtors (mat : List (List MPat)) : List MCtor :=
  let rec go (acc : List MCtor) : List (List MPat) -> List MCtor
    | [] => acc.reverse
    | row :: rest =>
      match row with
      | .con h _ :: _ =>
        if acc.contains h then go acc rest else go (h :: acc) rest
      | _ => go acc rest
  go [] mat

/-- True iff `present` covers every constructor in `sig`. -/
def isCompleteSig (sig : CtorSig) (present : List MCtor) : Bool :=
  match sig with
  | .infinite => false
  | .finite all => all.all (fun c => present.contains c)

/-! Fail-closed Maranget `U(P, q)` usefulness predicate: returns `.ok true` iff pattern vector `q`
    matches at least one value not matched by any row in `mat`, `.ok false` iff provably redundant,
    and `.error _` if recursion depth is exhausted. -/
mutual
  def isUsefulTryAll (fuel' : Nat) (oracle : MarangetOracle) (ty : MColTy)
      (tyRest : List MColTy) (mat : List (List MPat)) (prest : List MPat) :
      List MCtor -> Except String Bool
    | [] => .ok false
    | c :: rest =>
      let specMat := specializeMatrix c mat
      let argTys := oracle.argTysOf ty c
      match isUseful fuel' oracle (argTys ++ tyRest) specMat (replicateWild c.arity ++ prest) with
      | .error e => .error e
      | .ok true => .ok true
      | .ok false => isUsefulTryAll fuel' oracle ty tyRest mat prest rest

  def isUseful (fuel : Nat) (oracle : MarangetOracle) (colTys : List MColTy)
      (mat : List (List MPat)) (vec : List MPat) : Except String Bool :=
    match fuel with
    | 0 => .error "pattern redundancy check depth exceeded"
    | fuel' + 1 =>
      match vec, colTys with
      | [], _ => .ok mat.isEmpty
      | p :: prest, ty :: tyRest =>
        match p with
        | .con c args =>
          let specMat := specializeMatrix c mat
          let argTys := oracle.argTysOf ty c
          isUseful fuel' oracle (argTys ++ tyRest) specMat (args ++ prest)
        | .wild =>
          let present := headCtors mat
          let sig := oracle.sigOf ty
          if isCompleteSig sig present then
            match sig with
            | .finite all => isUsefulTryAll fuel' oracle ty tyRest mat prest all
            | .infinite => .ok false
          else
            isUseful fuel' oracle tyRest (defaultMatrix mat) prest
      | _, [] => .ok mat.isEmpty
end

/-- Pretty-print a witness constructor applied to rendered sub-witnesses. -/
private def renderWitness (c : MCtor) (args : List String) : String :=
  match c with
  | .boolLit true => "True"
  | .boolLit false => "False"
  | .intLit n => toString n
  | .charLit ch => s!"'{ch}'"
  | .unitLit => "()"
  | .tuple _ => "(" ++ String.intercalate ", " args ++ ")"
  | .adtCtor name _ =>
    if args.isEmpty then name
    else
      let wrapped := args.map fun a =>
        if a.contains ' ' && !(a.startsWith "(") && !(a.startsWith "{") then s!"({a})" else a
      name ++ " " ++ String.intercalate " " wrapped
  | .recordCtor typeName fnames =>
    let pairs := (fnames.zip args).map (fun (f, v) => s!"{f} = {v}")
    s!"{typeName} \{ {String.intercalate ", " pairs} }"

/-! Fail-closed Maranget `I(P, n)` missing-pattern witness finder.
    Returns `.error _` if recursion depth is exhausted (NEVER silently reports exhaustive!). -/
mutual
  def findMissingTryAll (fuel' : Nat) (oracle : MarangetOracle) (ty : MColTy)
      (tyRest : List MColTy) (mat : List (List MPat)) :
      List MCtor -> Except String (Option (List String))
    | [] => .ok none
    | c :: rest =>
      let specMat := specializeMatrix c mat
      let argTys := oracle.argTysOf ty c
      match findMissing fuel' oracle (argTys ++ tyRest) specMat with
      | .error e => .error e
      | .ok none => findMissingTryAll fuel' oracle ty tyRest mat rest
      | .ok (some wit) =>
        let ar := c.arity
        let argWits := wit.take ar
        let tailWits := wit.drop ar
        .ok (some (renderWitness c argWits :: tailWits))

  def findMissing (fuel : Nat) (oracle : MarangetOracle) (colTys : List MColTy)
      (mat : List (List MPat)) : Except String (Option (List String)) :=
    match fuel with
    | 0 => .error "pattern exhaustiveness check depth exceeded"
    | fuel' + 1 =>
      match colTys with
      | [] => .ok (if mat.isEmpty then some [] else none)
      | ty :: tyRest =>
        let present := headCtors mat
        let sig := oracle.sigOf ty
        if isCompleteSig sig present then
          match sig with
          | .finite all => findMissingTryAll fuel' oracle ty tyRest mat all
          | .infinite => .ok none
        else
          match findMissing fuel' oracle tyRest (defaultMatrix mat) with
          | .error e => .error e
          | .ok none => .ok none
          | .ok (some tailWits) =>
            match sig with
            | .finite all =>
              match all.find? (fun c => !present.contains c) with
              | some missingC =>
                let w := renderWitness missingC (List.replicate missingC.arity "_")
                .ok (some (w :: tailWits))
              | none => .ok (some ("_" :: tailWits))
            | .infinite =>
              .ok (some ("_" :: tailWits))
end

/-- Check exhaustiveness and arm redundancy for a `case` expression's pattern list. -/
inductive ExhaustCheckResult where
  | ok
  | redundantArm (armIndex : Nat)
  | missingPattern (witness : String)
  | depthExceeded (message : String)
  deriving Repr, BEq

def checkPatterns (oracle : MarangetOracle) (scrutTy : MColTy) (pats : List MPat) :
    ExhaustCheckResult :=
  let rec checkRows (idx : Nat) (seen : List (List MPat)) : List MPat -> ExhaustCheckResult
    | [] =>
      match findMissing 256 oracle [scrutTy] seen with
      | .error msg => .depthExceeded msg
      | .ok none => .ok
      | .ok (some (w :: _)) => .missingPattern w
      | .ok (some []) => .missingPattern "_"
    | p :: rest =>
      match isUseful 256 oracle [scrutTy] seen [p] with
      | .error msg => .depthExceeded msg
      | .ok false => .redundantArm idx
      | .ok true => checkRows (idx + 1) (seen ++ [[p]]) rest
  checkRows 0 [] pats

end Xylem.Core
