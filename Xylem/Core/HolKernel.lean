import Xylem.Core.Int64
import Xylem.Core.BitWires

namespace Xylem.Core

/-!
Built-in LCF-style Higher-Order Logic (HOL) Kernel for Xylem v1 (SPEC.md Section 7).
- Pure, total, proof-friendly Lean 4 (zero `Id.run`, zero `let mut`, zero `partial`).
- Opaque `Thm` type (`private mk ::`): NO external module can construct a `Thm` except through
  the verified primitive inference rules below.
- Fail-closed throughout:
  * All variable-collection, substitution, alpha-equivalence, key-encoding, and typing helpers
    return explicit `.error` on fuel exhaustion (zero silent `| 0 => t` or `| 0 => []` fallbacks).
  * Scoped free-variable typing enforces that every variable name carries a single consistent
    `HolTy` across hypotheses and conclusions.
  * Injective length-prefixed structural term keys (`holTermKeyChecked`) prevent any lossy
    `render` collisions in the linear arithmetic solver (`HolLin`).
  * Finite-only `.floatLit` enforcement (`!isNaN && !isInf`) in typing and `alphaEq`.
  * Theory-aware `.ctorApp`/`.matchCtor` validation in `Thm.matchReduce` and `Thm.defUnfold`.
  * Strict positivity + eigenvariable freshness against BOTH `outerHyps` AND `goal` in
    `Thm.adtInduction`.
  * Domain-guarded `Thm.defUnfold` for `requires`-guarded recursive (`decreases`) functions.
-/

inductive HolTy where
  | bool
  | int
  | byte
  | float
  | char
  | string
  | unit
  | array (elem : HolTy)
  | arena (elem : HolTy)
  | tuple (elems : List HolTy)
  | adt (name : String) (args : List HolTy)
  | arrow (dom cod : HolTy)
  | tvar (name : String)
  deriving Repr

mutual
  def HolTy.beq : HolTy -> HolTy -> Bool
    | .bool, .bool => true
    | .int, .int => true
    | .byte, .byte => true
    | .float, .float => true
    | .char, .char => true
    | .string, .string => true
    | .unit, .unit => true
    | .array a, .array b => HolTy.beq a b
    | .arena a, .arena b => HolTy.beq a b
    | .tuple as, .tuple bs => HolTy.beqList as bs
    | .adt na as, .adt nb bs => na == nb && HolTy.beqList as bs
    | .arrow d1 c1, .arrow d2 c2 => HolTy.beq d1 d2 && HolTy.beq c1 c2
    | .tvar n1, .tvar n2 => n1 == n2
    | _, _ => false

  def HolTy.beqList : List HolTy -> List HolTy -> Bool
    | [], [] => true
    | a :: as, b :: bs => HolTy.beq a b && HolTy.beqList as bs
    | _, _ => false
end

instance : BEq HolTy := ⟨HolTy.beq⟩

/-- Constructor labels are local to an ADT. Use this only for the label
    and for resolving short source names, never for comparing types. -/
def holTypeLabel (name : String) : String := (name.splitOn ".").getLast?.getD name

def HolTy.render : HolTy -> String :=
  let rec go (fuel : Nat) (t : HolTy) : String :=
    match fuel with
    | 0 => "..."
    | fuel' + 1 =>
      match t with
      | .bool => "Bool"
      | .int => "Int"
      | .byte => "Byte"
      | .float => "Float"
      | .char => "Char"
      | .string => "String"
      | .unit => "Unit"
      | .array e => s!"(Array {go fuel' e})"
      | .arena e => s!"(Arena {go fuel' e})"
      | .tuple es => "(" ++ String.intercalate ", " (es.map (go fuel')) ++ ")"
      | .adt name [] => name
      | .adt name args => s!"({name} {String.intercalate " " (args.map (go fuel'))})"
      | .arrow a b => s!"({go fuel' a} -> {go fuel' b})"
      | .tvar n => n
  go 64

/-- Simply-typed Higher-Order Logic term language. -/
inductive HolTerm where
  | var (name : String) (ty : HolTy)
  | const (name : String) (ty : HolTy)
  | boolLit (val : Bool)
  | charLit (val : Char)
  | intLit (val : Int)
  | strLit (val : String)
  | floatLit (raw : String) (val : Float)
  | app (fn arg : HolTerm)
  | lam (param : String) (paramTy : HolTy) (body : HolTerm)
  | eq (lhs rhs : HolTerm)
  | not (p : HolTerm)
  | and (lhs rhs : HolTerm)
  | or (lhs rhs : HolTerm)
  | imp (lhs rhs : HolTerm)
  | ite (cond onTrue onFalse : HolTerm)
  | forall (param : String) (paramTy : HolTy) (body : HolTerm)
  | exists (param : String) (paramTy : HolTy) (body : HolTerm)
  | add (lhs rhs : HolTerm)
  | sub (lhs rhs : HolTerm)
  | mul (lhs rhs : HolTerm)
  | ediv (lhs rhs : HolTerm)
  | emod (lhs rhs : HolTerm)
  | neg (arg : HolTerm)
  | lt (lhs rhs : HolTerm)
  | le (lhs rhs : HolTerm)
  | ctorApp (adtName ctorName : String) (args : List HolTerm) (ty : HolTy)
  | matchCtor (scrut : HolTerm) (adtName : String)
      (arms : List (String × List (String × HolTy) × HolTerm)) (resTy : HolTy)
  deriving Repr

def HolTerm.gt (a b : HolTerm) : HolTerm := .lt b a
def HolTerm.ge (a b : HolTerm) : HolTerm := .le b a
def HolTerm.neq (a b : HolTerm) : HolTerm := .not (.eq a b)

def HolTerm.inI64 (t : HolTerm) : HolTerm :=
  .and (.le (.intLit i64Min) t) (.le t (.intLit i64Max))

def HolTerm.byteToInt (t : HolTerm) : HolTerm :=
  .app (.const "Byte.toInt" (.arrow .byte .int)) t

def HolTerm.inByte (t : HolTerm) : HolTerm :=
  .and (.le (.intLit 0) (.byteToInt t)) (.le (.byteToInt t) (.intLit 255))

def HolTerm.isFinite (t : HolTerm) : HolTerm :=
  .app (.const "Float.isFinite" (.arrow .float .bool)) t

def HolTerm.floatLe (a b : HolTerm) : HolTerm :=
  .app (.app (.const "Float.le" (.arrow .float (.arrow .float .bool))) a) b

def HolTerm.floatLt (a b : HolTerm) : HolTerm :=
  .app (.app (.const "Float.lt" (.arrow .float (.arrow .float .bool))) a) b

def HolTerm.floatAdd (a b : HolTerm) : HolTerm :=
  .app (.app (.const "Float.add" (.arrow .float (.arrow .float .float))) a) b

def HolTerm.floatSub (a b : HolTerm) : HolTerm :=
  .app (.app (.const "Float.sub" (.arrow .float (.arrow .float .float))) a) b

def HolTerm.floatMul (a b : HolTerm) : HolTerm :=
  .app (.app (.const "Float.mul" (.arrow .float (.arrow .float .float))) a) b

def HolTerm.floatDiv (a b : HolTerm) : HolTerm :=
  .app (.app (.const "Float.div" (.arrow .float (.arrow .float .float))) a) b

def HolTerm.floatNeg (a : HolTerm) : HolTerm :=
  .app (.const "Float.neg" (.arrow .float .float)) a

def HolTerm.floatAbs (a : HolTerm) : HolTerm :=
  .app (.const "Float.abs" (.arrow .float .float)) a

def HolTerm.floatSqrt (a : HolTerm) : HolTerm :=
  .app (.const "Float.sqrt" (.arrow .float .float)) a

def HolTerm.floatFromInt (a : HolTerm) : HolTerm :=
  .app (.const "Float.fromInt" (.arrow .int .float)) a

/-! ### `Float32` and the fixed-width integers

Neither has constructors, so the kernel names them itself. User code cannot redefine these types. -/

def holFloat32 : HolTy := .adt "Float32" []

def HolTerm.isFinite32 (t : HolTerm) : HolTerm :=
  .app (.const "Float32.isFinite" (.arrow holFloat32 .bool)) t

def HolTerm.float32Un (op : String) (a : HolTerm) : HolTerm :=
  .app (.const s!"Float32.{op}" (.arrow holFloat32 holFloat32)) a

def HolTerm.float32Bin (op : String) (a b : HolTerm) : HolTerm :=
  .app (.app (.const s!"Float32.{op}" (.arrow holFloat32 (.arrow holFloat32 holFloat32))) a) b

def HolTerm.float32Lt (a b : HolTerm) : HolTerm :=
  .app (.app (.const "Float32.lt" (.arrow holFloat32 (.arrow holFloat32 .bool))) a) b

def HolTerm.float32Le (a b : HolTerm) : HolTerm :=
  .app (.app (.const "Float32.le" (.arrow holFloat32 (.arrow holFloat32 .bool))) a) b

def HolTerm.float32Lit (raw : String) (f : Float) : HolTerm :=
  .app (.const "Float32.lit" (.arrow .float holFloat32)) (.floatLit raw f)

/-- A fixed-width integer type is the set of integers from `lo` to `hi`. `toInt` is the value of one, and
    `ofInt n` is the one with value `n`, about which nothing is known if `n` is out of range. -/
structure HolFixedInt where
  toInt : String
  ofInt : String
  lo : Int
  hi : Int
  deriving Repr

def byteFormat : HolFixedInt := { toInt := "Byte.toInt", ofInt := "Byte.lit", lo := 0, hi := 255 }

def holFixedInt? : HolTy -> Option HolFixedInt
  | .byte => some byteFormat
  | .adt "Int32" [] => some { toInt := "Int32.toInt", ofInt := "Int32.ofInt", lo := i32Min, hi := i32Max }
  | .adt "UInt32" [] => some { toInt := "UInt32.toInt", ofInt := "UInt32.ofInt", lo := 0, hi := Int.ofNat u32Max }
  -- `UInt64.toInt` is the program's function, which returns a `Maybe`.
  | .adt "UInt64" [] => some { toInt := "UInt64.value", ofInt := "UInt64.ofInt", lo := 0, hi := Int.ofNat u64Max }
  | _ => none

def HolTerm.fixedToInt (f : HolFixedInt) (ty : HolTy) (t : HolTerm) : HolTerm :=
  .app (.const f.toInt (.arrow ty .int)) t

def HolTerm.fixedOfInt (f : HolFixedInt) (ty : HolTy) (n : HolTerm) : HolTerm :=
  .app (.const f.ofInt (.arrow .int ty)) n

/-- The bounds of an `Int`-valued built-in function, whatever it is applied to. -/
def holAtomBounds? (fn : String) (headTy : HolTy) : Option (Int × Option Int) :=
  match fn, headTy with
  | "Array.length", .arrow (.array _) .int => some (0, none)
  | "Arena.len", .arrow (.arena _) .int => some (0, none)
  | "String.length", .arrow .string .int => some (0, none)
  | "Char.toInt", .arrow .char .int => some (0, some 0x10FFFF)
  | "UInt64.wrappingToInt", .arrow (.adt "UInt64" []) .int => some (i64Min, some i64Max)
  | _, .arrow ty .int => (holFixedInt? ty).bind fun f => if fn == f.toInt then some (f.lo, some f.hi) else none
  | _, _ => none

def HolTerm.arrLen (elemTy : HolTy) (arr : HolTerm) : HolTerm :=
  .app (.const "Array.length" (.arrow (.array elemTy) .int)) arr

def HolTerm.arnLen (elemTy : HolTy) (arn : HolTerm) : HolTerm :=
  .app (.const "Arena.len" (.arrow (.arena elemTy) .int)) arn

def HolTerm.strLen (s : HolTerm) : HolTerm :=
  .app (.const "String.length" (.arrow .string .int)) s

def HolTerm.mkAppChain (fn : HolTerm) (args : List HolTerm) : HolTerm :=
  args.foldl (fun acc a => .app acc a) fn

def HolTerm.mkForalls (vars : List (String × HolTy)) (body : HolTerm) : HolTerm :=
  vars.foldr (fun (n, t) acc => .forall n t acc) body

def HolTerm.mkImps (hyps : List HolTerm) (concl : HolTerm) : HolTerm :=
  hyps.foldr (fun h acc => .imp h acc) concl

/-- With the defining module's record metadata we can print a field projection
    rather than its single-arm match. Without that information keep the full term. -/
def HolTerm.renderWithFields (fields : List (String × List String)) : HolTerm -> String :=
  let rec go (fuel : Nat) (t : HolTerm) : String :=
    match fuel with
    | 0 => "..."
    | fuel' + 1 =>
      match t with
      | .var n _ => n
      | .const n _ => n
      | .boolLit true => "True"
      | .boolLit false => "False"
      | .charLit c => s!"'{c}'"
      | .intLit n => toString n
      | .strLit s => s!"\"{s}\""
      | .floatLit raw _ => raw
      | .app (.const "Byte.lit" (.arrow .int .byte)) (.intLit n) => s!"{n}u8"
      | .app f a =>
        -- Isar infers a generic head's types from all arguments together.
        -- Printing `((map m) f)` instead of `(map m f)` can lose the result type.
        let rec spine (n : Nat) (head : HolTerm) (args : List HolTerm) :=
          match n, head with
          | k + 1, .app g x => spine k g (x :: args)
          | _, _ => head :: args
        "(" ++ String.intercalate " " ((spine fuel' f [a]).map (go fuel')) ++ ")"
      | .lam v vt b => s!"(\\{v} : {vt.render}. {go fuel' b})"
      | .eq l r => s!"({go fuel' l} = {go fuel' r})"
      | .not p => s!"(~ {go fuel' p})"
      | .and l r => s!"({go fuel' l} /\\ {go fuel' r})"
      | .or l r => s!"({go fuel' l} \\/ {go fuel' r})"
      | .imp l r => s!"({go fuel' l} -> {go fuel' r})"
      | .ite c t f => s!"(case | {go fuel' c} -> {go fuel' t} | otherwise -> {go fuel' f})"
      | .forall v vt b => s!"(forall ({v} : {vt.render}). {go fuel' b})"
      | .exists v vt b => s!"(exists ({v} : {vt.render}). {go fuel' b})"
      | .add l r => s!"({go fuel' l} + {go fuel' r})"
      | .sub l r => s!"({go fuel' l} - {go fuel' r})"
      | .mul l r => s!"({go fuel' l} * {go fuel' r})"
      | .ediv l r => s!"({go fuel' l} / {go fuel' r})"
      | .emod l r => s!"({go fuel' l} % {go fuel' r})"
      | .neg a => s!"(-{go fuel' a})"
      | .lt l r => s!"({go fuel' l} < {go fuel' r})"
      | .le l r => s!"({go fuel' l} <= {go fuel' r})"
      -- Keep even phantom type arguments when a generated `show`/`have` is reparsed.
      | .ctorApp _ cname args ty@(.adt _ (_ :: _)) =>
        let body := String.intercalate " " (cname :: args.map (go fuel'))
        s!"({body} : {ty.render})"
      | .ctorApp "_Tuple" "_Tuple" args (.tuple _) => s!"({String.intercalate ", " (args.map (go fuel'))})"
      | .ctorApp "_Array" "_Array" [] ty@(.array _) => s!"([] : {ty.render})"
      | .ctorApp _ cname [] _ => cname
      | .ctorApp _ cname args _ => s!"({cname} {String.intercalate " " (args.map (go fuel'))})"
      | .matchCtor s name arms _ =>
        let projection : Option String := do
          let [(ctor, ps, .var v _)] := arms | none
          let [(_, names)] := fields.filter (fun (n, _) => n == name) | none
          guard (ctor == holTypeLabel name && names.length == ps.length)
          let i <- ps.findIdx? (fun (n, _) => n == v)
          names[i]?
        let armStrs := arms.map fun (cn, ps, b) =>
          let pStr := if ps.isEmpty then "" else " " ++ String.intercalate " " (ps.map Prod.fst)
          s!"{cn}{pStr} => {go fuel' b}"
        match projection with
        | some field => s!"{go fuel' s}.{field}"
        | none => s!"(match {go fuel' s} with {String.intercalate " | " armStrs})"
  go 128

def HolTerm.render : HolTerm -> String := HolTerm.renderWithFields []

/-! ### Injective Length-Prefixed Canonical Keys (`holTyKeyChecked`, `holTermKeyChecked`) -/

def encStr (s : String) : String :=
  s!"{s.length}:{s}"

/-- Fail-closed injective canonical string key for `HolTy`. -/
def holTyKeyChecked (fuel : Nat) (t : HolTy) : Except String String :=
  match fuel with
  | 0 => .error "HOL kernel: type key depth exceeded"
  | fuel' + 1 =>
    match t with
    | .bool => .ok "B"
    | .int => .ok "I"
    | .byte => .ok "Y"
    | .float => .ok "F"
    | .char => .ok "C"
    | .string => .ok "S"
    | .unit => .ok "U"
    | .array e => do .ok s!"A({<- holTyKeyChecked fuel' e})"
    | .arena e => do .ok s!"R({<- holTyKeyChecked fuel' e})"
    | .tuple es => do
      let ks <- es.mapM (holTyKeyChecked fuel')
      .ok s!"T{es.length}({String.intercalate "," ks})"
    | .adt n args => do
      let ks <- args.mapM (holTyKeyChecked fuel')
      .ok s!"D({encStr n},{args.length},{String.intercalate "," ks})"
    | .arrow d c => do
      let dk <- holTyKeyChecked fuel' d
      let ck <- holTyKeyChecked fuel' c
      .ok s!"W({dk},{ck})"
    | .tvar n => .ok s!"V({encStr n})"

/-- Fail-closed injective canonical string key for `HolTerm` (used by `HolLin` so distinct
    syntactic classes — `.var` vs `.const` vs `.ctorApp`, different types, or deep terms —
    can NEVER collide). -/
def holTermKeyChecked (fuel : Nat) (t : HolTerm) : Except String String :=
  match fuel with
  | 0 => .error "HOL kernel: term key depth exceeded"
  | fuel' + 1 =>
    match t with
    | .var n ty => do .ok s!"v({encStr n},{<- holTyKeyChecked 128 ty})"
    | .const n ty => do .ok s!"c({encStr n},{<- holTyKeyChecked 128 ty})"
    | .boolLit true => .ok "b(1)"
    | .boolLit false => .ok "b(0)"
    | .charLit c => .ok s!"h({c.toNat})"
    | .intLit n => .ok s!"i({n})"
    | .strLit s => .ok s!"s({encStr s})"
    | .floatLit _ fv =>
      if fv.isNaN || fv.isInf then .error "HOL kernel: non-finite float literal in key"
      else
        -- Normalize `-0.0` and `+0.0` to the same canonical key (IEEE equality `-0.0 == 0.0`).
        let normBits := if fv == 0.0 then (0.0 : Float).toBits else fv.toBits
        .ok s!"f({normBits})"
    | .app f a => do .ok s!"a({<- holTermKeyChecked fuel' f},{<- holTermKeyChecked fuel' a})"
    | .lam v vt b => do
      .ok s!"l({encStr v},{<- holTyKeyChecked 128 vt},{<- holTermKeyChecked fuel' b})"
    | .eq l r => do .ok s!"=({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .not p => do .ok s!"~({<- holTermKeyChecked fuel' p})"
    | .and l r => do .ok s!"&({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .or l r => do .ok s!"|({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .imp l r => do .ok s!">({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .ite c x y => do
      .ok s!"?({<- holTermKeyChecked fuel' c},{<- holTermKeyChecked fuel' x},{<- holTermKeyChecked fuel' y})"
    | .forall v vt b => do
      .ok s!"Q({encStr v},{<- holTyKeyChecked 128 vt},{<- holTermKeyChecked fuel' b})"
    | .exists v vt b => do
      .ok s!"E({encStr v},{<- holTyKeyChecked 128 vt},{<- holTermKeyChecked fuel' b})"
    | .add l r => do .ok s!"+({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .sub l r => do .ok s!"-({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .mul l r => do .ok s!"*({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .ediv l r => do .ok s!"/({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .emod l r => do .ok s!"%({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .neg a => do .ok s!"n({<- holTermKeyChecked fuel' a})"
    | .lt l r => do .ok s!"<({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .le l r => do .ok s!"L({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .ctorApp adt cn args ty => do
      let aks <- args.mapM (holTermKeyChecked fuel')
      let tyk <- holTyKeyChecked 128 ty
      .ok s!"K({encStr adt},{encStr cn},{tyk},{args.length},{String.intercalate "," aks})"
    | .matchCtor s adt arms rty => do
      let sk <- holTermKeyChecked fuel' s
      let rtk <- holTyKeyChecked 128 rty
      let armKs <- arms.mapM fun (cn, ps, b) => do
        let pks <- ps.mapM fun (pn, pt) => do
          .ok s!"({encStr pn}:{<- holTyKeyChecked 128 pt})"
        let bk <- holTermKeyChecked fuel' b
        .ok s!"({encStr cn},{ps.length},{String.intercalate "," pks},{bk})"
      .ok s!"M({sk},{encStr adt},{rtk},{arms.length},{String.intercalate "," armKs})"

/-! HOL Theory definitions (registered ADTs & pure functional function definitions). -/

structure HolCtorDef where
  name : String
  fieldTys : List HolTy
  deriving Repr, BEq

structure HolAdtDef where
  name : String
  typeParams : List String
  ctors : List HolCtorDef
  /-- Field names in constructor declaration order when this ADT originated from a Xylem `record`
      (empty for sum-type ADTs). Enables `.hol` dot-projection `r.field`. -/
  recordFields : List String := []
  deriving Repr, BEq

structure HolFnDef where
  name : String
  params : List (String × HolTy)
  retTy : HolTy
  body : HolTerm
  /-- Optional domain guard for `requires`-guarded recursive (`decreases`) functions:
      `Thm.defUnfold` attaches `precond?[params := args]` as a hypothesis so recursive equations
      can NEVER be unfolded outside their proven terminating domain. -/
  precond? : Option HolTerm := none
  deriving Repr

structure HolTheory where
  adts : List HolAdtDef
  defs : List HolFnDef
  /-- Names only, to resolve short type annotations without revealing any constructors. -/
  opaqueTypes : List String := []
  deriving Repr

def HolTheory.empty : HolTheory := { adts := [], defs := [] }

def HolTheory.findAdt (thy : HolTheory) (name : String) : Option HolAdtDef :=
  thy.adts.find? (fun a => a.name == name)

def HolTheory.findDef (thy : HolTheory) (name : String) : Option HolFnDef :=
  thy.defs.find? (fun d => d.name == name)

/-- Fail-closed `HolTy` type-parameter substitution: returns `.error` on fuel exhaustion (`C3-S1-7`). -/
def substHolTyChecked (fuel : Nat) (env : List (String × HolTy)) (t : HolTy) : Except String HolTy :=
  match fuel with
  | 0 => .error "HOL kernel: type substitution depth exceeded"
  | fuel' + 1 =>
    match t with
    | .tvar n => match env.find? (fun (k, _) => k == n) with | some (_, ty) => .ok ty | none => .ok (.tvar n)
    | .array e => do .ok (.array (<- substHolTyChecked fuel' env e))
    | .arena e => do .ok (.arena (<- substHolTyChecked fuel' env e))
    | .tuple es => do .ok (.tuple (<- es.mapM (substHolTyChecked fuel' env)))
    | .adt n args => do .ok (.adt n (<- args.mapM (substHolTyChecked fuel' env)))
    | .arrow a b => do .ok (.arrow (<- substHolTyChecked fuel' env a) (<- substHolTyChecked fuel' env b))
    | other => .ok other

/-- Decide whether `ty` is provably inhabited given known parametrically-inhabited ADT names `inhab`
    (`C3-S1-1`: prevents `adtInduction` + `forallElim` from deriving `[] ⊢ False` on uninhabited ADTs
    such as `data Loop = Mk Loop` or mutual base-less cycles!). -/
def holTyInhabitedUnder (fuel : Nat) (thy : HolTheory) (inhab : List String) (ty : HolTy) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .int | .byte | .float | .bool | .char | .string | .unit | .tvar _ => true
    | .array _ | .arena _ => true
    | .tuple es => es.all (holTyInhabitedUnder fuel' thy inhab)
    | .arrow _ b => holTyInhabitedUnder fuel' thy inhab b
    | .adt name args =>
      -- Built-in number types, unless the theory defines a type of that name.
      ((thy.findAdt name).isNone && (ty == holFloat32 || (holFixedInt? ty).isSome)) ||
      inhab.contains name &&
      ((match thy.findAdt name with
        | some ad => ad.ctors.any (fun c => c.fieldTys.isEmpty)
        | none => false) ||
       args.all (holTyInhabitedUnder fuel' thy inhab))

private def hasDupNames (xs : List String) : Bool :=
  let rec go (seen : List String) : List String -> Bool
    | [] => false
    | x :: rest => if seen.contains x then true else go (x :: seen) rest
  go [] xs

/-- Least fixed point of ADT names in `thy` that have at least one well-founded base inhabitant.
    Fails closed (`[]`) if `thy.adts` contains duplicate ADT names (`REG-S1A-1`), so a duplicate
    later entry can never falsely mark a shadowed base-less first entry as inhabited. -/
def inhabitedAdtNames (thy : HolTheory) : List String :=
  if hasDupNames (thy.adts.map (·.name)) then []
  else
    let rec go (steps : Nat) (inhab : List String) : List String :=
      match steps with
      | 0 => inhab
      | s' + 1 =>
        let newly := thy.adts.filterMap fun a =>
          if !inhab.contains a.name &&
             a.ctors.any (fun c => c.fieldTys.all (holTyInhabitedUnder 64 thy inhab)) then
            some a.name
          else none
        if newly.isEmpty then inhab
        else go s' (newly ++ inhab)
    go (thy.adts.length + 1) []

/-- True iff concrete ADT instantiation `adtName adtArgs` is provably inhabited in `thy`. -/
def adtIsInhabited (thy : HolTheory) (adtName : String) (adtArgs : List HolTy) : Bool :=
  let inhab := inhabitedAdtNames thy
  holTyInhabitedUnder 64 thy inhab (.adt adtName adtArgs)

def holDedupStrings (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []

/-- Fail-closed ADT reference collector: returns `none` on fuel exhaustion (never `[]`). -/
def holTyCollectAdts (fuel : Nat) (t : HolTy) : Option (List String) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match t with
    | .adt n args =>
      args.foldlM (fun acc a => do
        let ds <- holTyCollectAdts fuel' a
        some (acc ++ ds)) [n]
    | .array e | .arena e => holTyCollectAdts fuel' e
    | .tuple es =>
      es.foldlM (fun acc e => do
        let ds <- holTyCollectAdts fuel' e
        some (acc ++ ds)) []
    | .arrow d c => do
      let dd <- holTyCollectAdts fuel' d
      let dc <- holTyCollectAdts fuel' c
      some (dd ++ dc)
    | _ => some []

def holTyMentionsParam (fuel : Nat) (pName : String) (t : HolTy) : Bool :=
  match fuel with
  | 0 => true -- conservative fail-closed
  | fuel' + 1 =>
    match t with
    | .tvar v => v == pName
    | .adt _ args => args.any (holTyMentionsParam fuel' pName)
    | .array e | .arena e => holTyMentionsParam fuel' pName e
    | .tuple es => es.any (holTyMentionsParam fuel' pName)
    | .arrow d c => holTyMentionsParam fuel' pName d || holTyMentionsParam fuel' pName c
    | _ => false

/-- Check strict positivity of `pName` inside `t`, threading a sound positive-memoized cache
    `memo` and a `depCycle` bit (`true` iff any sub-check relied on a `visited` cycle assumption,
    so tentative cycle results are NEVER inserted into `memo`). -/
def holAdtParamCheckTy (cf : Nat) (pName : String)
    (recCheck : List (String × Nat) -> String -> Nat -> Bool × Bool × List (String × Nat))
    (memo : List (String × Nat)) (t : HolTy) : Bool × Bool × List (String × Nat) :=
  match cf with
  | 0 => (false, false, memo)
  | cf' + 1 =>
    match t with
    | .arrow d c =>
      if holTyMentionsParam 64 pName d then (false, false, memo)
      else holAdtParamCheckTy cf' pName recCheck memo c
    | .array e | .arena e => holAdtParamCheckTy cf' pName recCheck memo e
    | .tuple es =>
      es.foldl (fun (ok, dep, m) e =>
        if !ok then (false, dep, m)
        else
          let (ok1, dep1, m1) := holAdtParamCheckTy cf' pName recCheck m e
          (ok1, dep || dep1, m1)) (true, false, memo)
    | .adt cn args =>
      ((List.range args.length).zip args).foldl (fun (ok, dep, m) (i, arg) =>
        if !ok then (false, dep, m)
        else
          let (ok1, dep1, m1) := holAdtParamCheckTy cf' pName recCheck m arg
          if !ok1 then (false, dep || dep1, m1)
          else if !holTyMentionsParam 64 pName arg then (true, dep || dep1, m1)
          else
            let (ok2, dep2, m2) := recCheck m1 cn i
            (ok2, dep || dep1 || dep2, m2)) (true, false, memo)
    | _ => (true, false, memo)

def holAdtParamStrictlyPosMemo (fuel : Nat) (thy : HolTheory) (adtName : String)
    (adtDef : HolAdtDef) (visited : List (String × Nat)) (memo : List (String × Nat))
    (n : String) (idx : Nat) : Bool × Bool × List (String × Nat) :=
  match fuel with
  | 0 => (false, false, memo) -- conservative fail-closed
  | fuel' + 1 =>
    if memo.contains (n, idx) then (true, false, memo)
    else if visited.contains (n, idx) then (true, true, memo)
    else
      let vis' := (n, idx) :: visited
      let def? := if n == adtName then some adtDef else thy.findAdt n
      match def? with
      | none => (false, false, memo)
      | some ad =>
        match ad.typeParams[idx]? with
        | none => (false, false, memo)
        | some pName =>
          let (ok, dep, mFin) :=
            ad.ctors.foldl (fun (ok0, dep0, m0) c =>
              if !ok0 then (false, dep0, m0)
              else
                c.fieldTys.foldl (fun (ok1, dep1, m1) fty =>
                  if !ok1 then (false, dep1, m1)
                  else
                    let (ok2, dep2, m2) :=
                      holAdtParamCheckTy 64 pName
                        (holAdtParamStrictlyPosMemo fuel' thy adtName adtDef vis') m1 fty
                    (ok2, dep1 || dep2, m2)) (true, dep0, m0)) (true, false, memo)
          if ok then
            if !dep || visited.isEmpty then
              (true, false, if mFin.contains (n, idx) then mFin else (n, idx) :: mFin)
            else
              (true, true, mFin)
          else
            (false, false, mFin)

def holAdtParamStrictlyPos (fuel : Nat) (thy : HolTheory) (adtName : String)
    (adtDef : HolAdtDef) (visited : List (String × Nat)) (n : String) (idx : Nat) : Bool :=
  (holAdtParamStrictlyPosMemo fuel thy adtName adtDef visited [] n idx).1

def holAdtDeps (thy : HolTheory) (adtName : String) (adtDef : HolAdtDef) (n : String) :
    Option (List String) :=
  let def? := if n == adtName then some adtDef else thy.findAdt n
  match def? with
  | some ad => do
    let raw <- ad.ctors.foldlM (fun acc c =>
      c.fieldTys.foldlM (fun a f => do
        let ds <- holTyCollectAdts 64 f
        some (a ++ ds)) acc) []
    some (holDedupStrings raw)
  | none => some []

def holAdtReachesDfs (fuel : Nat) (thy : HolTheory) (adtName : String) (adtDef : HolAdtDef)
    (target : String) (visited : List String) (work : List String) : Bool :=
  match fuel with
  | 0 => true -- conservative fail-closed
  | fuel' + 1 =>
    match work with
    | [] => false
    | cur :: rest =>
      if cur == target then true
      else if visited.contains cur then holAdtReachesDfs fuel' thy adtName adtDef target visited rest
      else
        match holAdtDeps thy adtName adtDef cur with
        | none => true -- conservative fail-closed on deep type nesting
        | some deps =>
          let vis' := cur :: visited
          let freshDeps := deps.filter (fun d => !vis'.contains d && !rest.contains d)
          holAdtReachesDfs fuel' thy adtName adtDef target vis' (freshDeps ++ rest)

def holAdtReaches (thy : HolTheory) (adtName : String) (adtDef : HolAdtDef)
    (src target : String) : Bool :=
  holAdtReachesDfs 256 thy adtName adtDef target [] [src]

def holMentionsScc (fuel : Nat) (thy : HolTheory) (adtName : String) (adtDef : HolAdtDef)
    (t : HolTy) : Bool :=
  match fuel with
  | 0 => true -- conservative fail-closed
  | fuel' + 1 =>
    match t with
    | .adt n args =>
      holAdtReaches thy adtName adtDef n adtName ||
        args.any (holMentionsScc fuel' thy adtName adtDef)
    | .array e | .arena e => holMentionsScc fuel' thy adtName adtDef e
    | .tuple es => es.any (holMentionsScc fuel' thy adtName adtDef)
    | .arrow d c =>
      holMentionsScc fuel' thy adtName adtDef d || holMentionsScc fuel' thy adtName adtDef c
    | _ => false

def holCheckPosMemo (fuel : Nat) (thy : HolTheory) (adtName : String) (adtDef : HolAdtDef)
    (memo : List (String × Nat)) (t : HolTy) : Bool × List (String × Nat) :=
  match fuel with
  | 0 => (false, memo) -- conservative fail-closed
  | fuel' + 1 =>
    match t with
    | .arrow dom cod =>
      if holMentionsScc 64 thy adtName adtDef dom then (false, memo)
      else holCheckPosMemo fuel' thy adtName adtDef memo cod
    | .array e | .arena e => holCheckPosMemo fuel' thy adtName adtDef memo e
    | .tuple es =>
      es.foldl (fun (ok, m) e =>
        if !ok then (false, m)
        else holCheckPosMemo fuel' thy adtName adtDef m e) (true, memo)
    | .adt cn args =>
      ((List.range args.length).zip args).foldl (fun (ok, m) (i, arg) =>
        if !ok then (false, m)
        else
          let (ok1, m1) := holCheckPosMemo fuel' thy adtName adtDef m arg
          if !ok1 then (false, m1)
          else if !holMentionsScc 64 thy adtName adtDef arg then (true, m1)
          else
            let (ok2, _, m2) := holAdtParamStrictlyPosMemo 64 thy adtName adtDef [] m1 cn i
            (ok2, m2)) (true, memo)
    | _ => (true, memo)

def holCheckPos (fuel : Nat) (thy : HolTheory) (adtName : String) (adtDef : HolAdtDef)
    (t : HolTy) : Bool :=
  (holCheckPosMemo fuel thy adtName adtDef [] t).1

/-- Check strict positivity of an ADT definition in `thy` across direct self-reference,
    indirect parameterized ADT reference (`Neg a = Mk (a -> Int)`, `Bad = MkBad (Neg Bad)`),
    and mutually recursive ADT cycles (`A = MkA (B -> Bool)`, `B = MkB A`). -/
def adtIsStrictlyPositive (thy : HolTheory) (adtName : String) (adtDef : HolAdtDef) : Bool :=
  let sccPeers := thy.adts.filter (fun ad =>
    ad.name != adtName &&
    holAdtReaches thy adtName adtDef ad.name adtName &&
    holAdtReaches thy adtName adtDef adtName ad.name)
  ((adtDef :: sccPeers).foldl (fun (ok, m) ad =>
    if !ok then (false, m)
    else
      ad.ctors.foldl (fun (ok1, m1) cdef =>
        if !ok1 then (false, m1)
        else
          cdef.fieldTys.foldl (fun (ok2, m2) fty =>
            if !ok2 then (false, m2)
            else holCheckPosMemo 64 thy adtName adtDef m2 fty) (true, m1)) (true, m)) (true, [])).1

/-! ### Fail-Closed Scoped Free Variables & Theory-Aware Typechecking -/

private def mergeFreeVarTypes (a b : List (String × HolTy)) : Except String (List (String × HolTy)) :=
  b.foldlM (fun acc (n, ty) =>
    match acc.find? (fun (k, _) => k == n) with
    | none => .ok (acc ++ [(n, ty)])
    | some (_, ty0) =>
      if ty0 == ty then .ok acc
      else .error s!"HOL kernel: variable `{n}` used with conflicting types `{ty0.render}` and `{ty.render}`") a

/-- Fail-closed scoped free-variable type collector:
    - Returns `.error` on fuel exhaustion (zero silent `[]` fallback).
    - Enforces consistent variable typing across every free occurrence and every binder.
    - Rejects duplicate pattern binder names inside `.matchCtor`. -/
def freeVarTypesChecked (fuel : Nat) (t : HolTerm) : Except String (List (String × HolTy)) :=
  match fuel with
  | 0 => .error "HOL kernel: free-variable analysis depth exceeded"
  | fuel' + 1 =>
    match t with
    | .var n ty => .ok [(n, ty)]
    | .const _ _ | .boolLit _ | .charLit _ | .intLit _ | .strLit _ | .floatLit _ _ => .ok []
    | .app f a | .eq f a | .and f a | .or f a | .imp f a
    | .add f a | .sub f a | .mul f a | .ediv f a | .emod f a | .lt f a | .le f a => do
      let ff <- freeVarTypesChecked fuel' f
      let af <- freeVarTypesChecked fuel' a
      mergeFreeVarTypes ff af
    | .not a | .neg a => freeVarTypesChecked fuel' a
    | .ite c t1 t2 => do
      let cf <- freeVarTypesChecked fuel' c
      let t1f <- freeVarTypesChecked fuel' t1
      let t2f <- freeVarTypesChecked fuel' t2
      let m1 <- mergeFreeVarTypes cf t1f
      mergeFreeVarTypes m1 t2f
    | .lam v vty b | .forall v vty b | .exists v vty b => do
      let bf <- freeVarTypesChecked fuel' b
      match bf.find? (fun (k, _) => k == v) with
      | some (_, ty') =>
        if ty' != vty then
          .error s!"HOL kernel: bound variable `{v} : {vty.render}` used at conflicting type `{ty'.render}`"
        else .ok (bf.filter (fun (k, _) => k != v))
      | none => .ok bf
    | .ctorApp _ _ args _ =>
      args.foldlM (fun acc a => do
        let af <- freeVarTypesChecked fuel' a
        mergeFreeVarTypes acc af) []
    | .matchCtor s _ arms _ => do
      let sf <- freeVarTypesChecked fuel' s
      arms.foldlM (fun acc (cn, ps, b) => do
        let pNames := ps.map Prod.fst
        if hasDupNames pNames then
          .error s!"HOL kernel: duplicate pattern binder in match arm `{cn}`"
        else do
          let bf <- freeVarTypesChecked fuel' b
          let okBinders <- ps.foldlM (fun _ (pn, pty) =>
            match bf.find? (fun (k, _) => k == pn) with
            | some (_, ty') =>
              if ty' != pty then
                .error s!"HOL kernel: match binder `{pn} : {pty.render}` used at conflicting type `{ty'.render}`"
              else .ok ()
            | none => .ok ()) ()
          let _ := okBinders
          let stripped := bf.filter (fun (k, _) => !pNames.contains k)
          mergeFreeVarTypes acc stripped) sf

/-- Fail-closed free variable name collector (delegates to `freeVarTypesChecked`). -/
def freeVarNamesChecked (fuel : Nat) (t : HolTerm) : Except String (List String) := do
  let fvs <- freeVarTypesChecked fuel t
  .ok (fvs.map Prod.fst)

/-- Check that a list of terms share mutually consistent free-variable types. -/
def checkConsistentVarTypes (fuel : Nat) (terms : List HolTerm) :
    Except String (List (String × HolTy)) :=
  terms.foldlM (fun acc t => do
    let fvs <- freeVarTypesChecked fuel t
    mergeFreeVarTypes acc fvs) []

/-- Fail-closed, optionally theory-aware simple typechecker for `HolTerm`.
    Rejects non-finite `.floatLit` (`NaN`/`Inf`), validates `_Tuple`/`_Array` structural constructors,
    and when `thy? = some thy`, validates ADT existence, type-arg arity, constructor signatures,
    match exhaustiveness, and arm binder types. -/
def holTermTyInChecked (fuel : Nat) (thy? : Option HolTheory) (t : HolTerm) :
    Except String HolTy :=
  match fuel with
  | 0 => .error "HOL kernel: typecheck depth exceeded"
  | fuel' + 1 =>
    match t with
    | .var _ ty | .const _ ty => .ok ty
    | .boolLit _ => .ok .bool
    | .charLit _ => .ok .char
    | .intLit _ => .ok .int
    | .strLit _ => .ok .string
    | .floatLit raw fv =>
      if fv.isNaN || fv.isInf then .error s!"HOL kernel: non-finite float literal `{raw}`"
      else .ok .float
    | .app f a => do
      let tf <- holTermTyInChecked fuel' thy? f
      let ta <- holTermTyInChecked fuel' thy? a
      match tf with
      | .arrow dom cod =>
        if dom == ta then .ok cod
        else .error s!"HOL kernel: application type mismatch (`{dom.render}` vs `{ta.render}`)"
      | _ => .error s!"HOL kernel: cannot apply non-function of type `{tf.render}`"
    | .lam _ pty body => do
      let rty <- holTermTyInChecked fuel' thy? body
      .ok (.arrow pty rty)
    | .eq l r => do
      let tl <- holTermTyInChecked fuel' thy? l
      let tr <- holTermTyInChecked fuel' thy? r
      if tl == tr then .ok .bool
      else .error s!"HOL kernel: equality type mismatch (`{tl.render}` vs `{tr.render}`)"
    | .not p => do
      let tp <- holTermTyInChecked fuel' thy? p
      if tp == .bool then .ok .bool else .error "HOL kernel: `not` expects Bool"
    | .and l r | .or l r | .imp l r => do
      let tl <- holTermTyInChecked fuel' thy? l
      let tr <- holTermTyInChecked fuel' thy? r
      if tl == .bool && tr == .bool then .ok .bool
      else .error "HOL kernel: boolean connective expects Bool operands"
    | .ite c t1 t2 => do
      let tc <- holTermTyInChecked fuel' thy? c
      let ty1 <- holTermTyInChecked fuel' thy? t1
      let ty2 <- holTermTyInChecked fuel' thy? t2
      if tc != .bool then .error "HOL kernel: guard condition must be Bool"
      else if ty1 != ty2 then .error "HOL kernel: guard branches have mismatched types"
      else .ok ty1
    | .forall _ _ b | .exists _ _ b => do
      let tb <- holTermTyInChecked fuel' thy? b
      if tb == .bool then .ok .bool else .error "HOL kernel: quantifier body must be Bool"
    | .add l r | .sub l r | .mul l r | .ediv l r | .emod l r => do
      let tl <- holTermTyInChecked fuel' thy? l
      let tr <- holTermTyInChecked fuel' thy? r
      if tl == .int && tr == .int then .ok .int
      else .error "HOL kernel: integer arithmetic expects Int operands"
    | .neg a => do
      let ta <- holTermTyInChecked fuel' thy? a
      if ta == .int then .ok .int else .error "HOL kernel: unary `-` expects Int"
    | .lt l r | .le l r => do
      let tl <- holTermTyInChecked fuel' thy? l
      let tr <- holTermTyInChecked fuel' thy? r
      if tl == .int && tr == .int then .ok .bool
      else .error "HOL kernel: integer comparison expects Int operands"
    | .ctorApp adtName cname args ty => do
      let argTys <- args.mapM (holTermTyInChecked fuel' thy?)
      if adtName == "_Tuple" && cname == "_Tuple" then
        if ty == .tuple argTys then .ok ty
        else .error "HOL kernel: `_Tuple` constructor type mismatch"
      else if adtName == "_Array" && cname == "_Array" then
        match ty with
        | .array elemTy =>
          if argTys.all (· == elemTy) then .ok ty
          else .error "HOL kernel: `_Array` element type mismatch"
        | _ => .error "HOL kernel: `_Array` constructor must have Array type"
      else
        match thy? with
        | none => .ok ty
        | some thy =>
          match thy.findAdt adtName with
          | none => .error s!"HOL kernel: unknown ADT `{adtName}` in constructor `{cname}`"
          | some adtDef =>
            match ty with
            | .adt tn targs =>
              if tn != adtName || targs.length != adtDef.typeParams.length then
                .error s!"HOL kernel: ADT `{adtName}` type mismatch on `{cname}`"
              else
                match adtDef.ctors.find? (fun c => c.name == cname) with
                | none => .error s!"HOL kernel: unknown constructor `{cname}` on ADT `{adtName}`"
                | some cdef => do
                  let tyEnv := adtDef.typeParams.zip targs
                  let instFields <- cdef.fieldTys.mapM (substHolTyChecked 64 tyEnv)
                  if argTys.length != instFields.length ||
                     !(argTys.zip instFields).all (fun (a, b) => a == b) then
                    .error s!"HOL kernel: constructor `{cname}` argument types do not match ADT `{adtName}`"
                  else .ok ty
            | _ => .error s!"HOL kernel: constructor `{cname}` result type must be `{adtName}`"
    | .matchCtor scrut adtName arms resTy => do
      let scrutTy <- holTermTyInChecked fuel' thy? scrut
      if arms.isEmpty then
        .error "HOL kernel: empty `matchCtor` expression"
      else if hasDupNames (arms.map (fun (cn, _, _) => cn)) then
        .error s!"HOL kernel: duplicate constructor arm in `matchCtor` on `{adtName}`"
      else do
        for (cn, ps, b) in arms do
          if hasDupNames (ps.map Prod.fst) then
            throw s!"HOL kernel: duplicate binder in `matchCtor` arm `{cn}`"
          let bt <- holTermTyInChecked fuel' thy? b
          if bt != resTy then
            throw s!"HOL kernel: `matchCtor` arm `{cn}` type `{bt.render}` ≠ `{resTy.render}`"
        if adtName == "_Tuple" then
          match scrutTy, arms with
          | .tuple es, [("_Tuple", ps, _)] =>
            if ps.length == es.length && (ps.zip es).all (fun ((_, pt), et) => pt == et) then
              .ok resTy
            else .error "HOL kernel: `_Tuple` match binder types do not match scrutinee"
          | _, _ => .error "HOL kernel: malformed `_Tuple` match expression"
        else
          match thy? with
          | none => .ok resTy
          | some thy =>
            match thy.findAdt adtName with
            | none => .error s!"HOL kernel: unknown ADT `{adtName}` in `matchCtor`"
            | some adtDef =>
              match scrutTy with
              | .adt tn targs =>
                if tn != adtName || targs.length != adtDef.typeParams.length then
                  .error s!"HOL kernel: `matchCtor` scrutinee type does not match ADT `{adtName}`"
                else if hasDupNames (adtDef.ctors.map (·.name)) then
                  .error s!"HOL kernel: ADT `{adtName}` contains duplicate constructor names"
                else if arms.length != adtDef.ctors.length then
                  .error s!"HOL kernel: `matchCtor` on `{adtName}` has {arms.length} arm(s), expected {adtDef.ctors.length}"
                else do
                  let tyEnv := adtDef.typeParams.zip targs
                  for cdef in adtDef.ctors do
                    match arms.find? (fun (cn, _, _) => cn == cdef.name) with
                    | none => throw s!"HOL kernel: non-exhaustive `matchCtor` on `{adtName}` (missing `{cdef.name}`)"
                    | some (_, ps, _) =>
                      let instFields <- cdef.fieldTys.mapM (substHolTyChecked 64 tyEnv)
                      if ps.length != instFields.length ||
                         !(ps.zip instFields).all (fun ((_, pt), ft) => pt == ft) then
                        throw s!"HOL kernel: `matchCtor` arm `{cdef.name}` binder types mismatch ADT `{adtName}`"
                  .ok resTy
              | _ => .error s!"HOL kernel: `matchCtor` scrutinee must have type `{adtName}`"

/-- Combined simple typecheck + scoped variable-type consistency check (fail-closed!). -/
def holTermWellTyped (thy? : Option HolTheory) (t : HolTerm) : Except String HolTy := do
  let ty <- holTermTyInChecked 1024 thy? t
  let _ <- freeVarTypesChecked 1024 t
  .ok ty

/-- Compatibility Option-returning typechecker (matches `holTermTyInChecked fuel none`). -/
def holTermTy? (fuel : Nat) (t : HolTerm) : Option HolTy :=
  match holTermTyInChecked fuel none t with
  | .ok ty => some ty
  | .error _ => none

/-- Convenience helper kept for read-only callers; kernel rules use `freeVarNamesChecked`. -/
def freeVarNames (fuel : Nat) (t : HolTerm) : List String :=
  match freeVarNamesChecked fuel t with
  | .ok xs => xs
  | .error _ => []

def freshAvoid (base : String) (avoid : List String) : String :=
  let rec go (fuel : Nat) (idx : Nat) : String :=
    match fuel with
    | 0 => s!"{base}_{idx}"
    | fuel' + 1 =>
      let cand := if idx == 0 then base else s!"{base}_{idx}"
      if avoid.contains cand then go fuel' (idx + 1) else cand
  go (avoid.length + 4) 0

/-- Fail-closed capture-avoiding substitution `t[target := repl]`:
    returns `.error` on fuel exhaustion (NEVER silently returns `t`!). -/
def substTermChecked (fuel : Nat) (target : String) (repl : HolTerm) (t : HolTerm) :
    Except String HolTerm :=
  match fuel with
  | 0 => .error "HOL kernel: substitution depth exceeded"
  | fuel' + 1 => do
    let replFvs <- freeVarNamesChecked 1024 repl
    match t with
    | .var n ty => .ok (if n == target then repl else .var n ty)
    | .const _ _ | .boolLit _ | .charLit _ | .intLit _ | .strLit _ | .floatLit _ _ => .ok t
    | .app f a => do .ok (.app (<- substTermChecked fuel' target repl f) (<- substTermChecked fuel' target repl a))
    | .eq l r => do .ok (.eq (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .not p => do .ok (.not (<- substTermChecked fuel' target repl p))
    | .and l r => do .ok (.and (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .or l r => do .ok (.or (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .imp l r => do .ok (.imp (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .ite c t1 t2 => do
      .ok (.ite (<- substTermChecked fuel' target repl c)
                (<- substTermChecked fuel' target repl t1)
                (<- substTermChecked fuel' target repl t2))
    | .add l r => do .ok (.add (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .sub l r => do .ok (.sub (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .mul l r => do .ok (.mul (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .ediv l r => do .ok (.ediv (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .emod l r => do .ok (.emod (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .neg a => do .ok (.neg (<- substTermChecked fuel' target repl a))
    | .lt l r => do .ok (.lt (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .le l r => do .ok (.le (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .ctorApp adt cn args ty => do
      let args' <- args.mapM (substTermChecked fuel' target repl)
      .ok (.ctorApp adt cn args' ty)
    | .lam v vty b =>
      if v == target then .ok (.lam v vty b)
      else if replFvs.contains v then do
        let bfvs <- freeVarNamesChecked 1024 b
        let avoid := target :: replFvs ++ bfvs
        let v' := freshAvoid v avoid
        let bRenamed <- substTermChecked fuel' v (.var v' vty) b
        .ok (.lam v' vty (<- substTermChecked fuel' target repl bRenamed))
      else do .ok (.lam v vty (<- substTermChecked fuel' target repl b))
    | .forall v vty b =>
      if v == target then .ok (.forall v vty b)
      else if replFvs.contains v then do
        let bfvs <- freeVarNamesChecked 1024 b
        let avoid := target :: replFvs ++ bfvs
        let v' := freshAvoid v avoid
        let bRenamed <- substTermChecked fuel' v (.var v' vty) b
        .ok (.forall v' vty (<- substTermChecked fuel' target repl bRenamed))
      else do .ok (.forall v vty (<- substTermChecked fuel' target repl b))
    | .exists v vty b =>
      if v == target then .ok (.exists v vty b)
      else if replFvs.contains v then do
        let bfvs <- freeVarNamesChecked 1024 b
        let avoid := target :: replFvs ++ bfvs
        let v' := freshAvoid v avoid
        let bRenamed <- substTermChecked fuel' v (.var v' vty) b
        .ok (.exists v' vty (<- substTermChecked fuel' target repl bRenamed))
      else do .ok (.exists v vty (<- substTermChecked fuel' target repl b))
    | .matchCtor s adt arms rty => do
      let s' <- substTermChecked fuel' target repl s
      let arms' <- arms.mapM fun (cn, ps, b) => do
        let pNames := ps.map Prod.fst
        if pNames.contains target then .ok (cn, ps, b)
        else do
          let bfvs <- freeVarNamesChecked 1024 b
          let baseAvoid := target :: pNames ++ replFvs ++ bfvs
          let (ps', bRenamed, _) <-
            ps.foldlM
              (fun (acc : List (String × HolTy) × HolTerm × List String) (pn, pty) => do
                let (pAcc, curB, avoid) := acc
                if replFvs.contains pn then
                  let fresh := freshAvoid pn avoid
                  let nextB <- substTermChecked fuel' pn (.var fresh pty) curB
                  .ok (pAcc ++ [(fresh, pty)], nextB, fresh :: avoid)
                else
                  .ok (pAcc ++ [(pn, pty)], curB, avoid))
              ([], b, baseAvoid)
          let bFinal <- substTermChecked fuel' target repl bRenamed
          .ok (cn, ps', bFinal)
      .ok (.matchCtor s' adt arms' rty)

/-- Fail-closed genuine simultaneous capture-avoiding substitution via two-stage fresh staging. -/
def substManyChecked (fuel : Nat) (bindings : List (String × HolTerm)) (t : HolTerm) :
    Except String HolTerm := do
  let dedup := bindings.foldl (fun (acc : List (String × HolTerm)) (v, e) =>
    if acc.any (fun (k, _) => k == v) then acc else acc ++ [(v, e)]) []
  let tfvs <- freeVarNamesChecked 1024 t
  let bindingFvs <- dedup.foldlM (fun acc (_, e) => do
    let efvs <- freeVarNamesChecked 1024 e
    .ok (acc ++ efvs)) []
  let baseAvoid := dedup.map Prod.fst ++ tfvs ++ bindingFvs
  let (staged, _) <-
    dedup.foldlM
      (fun (acc : List (String × String × HolTy × HolTerm) × List String) (v, e) => do
        let (items, avoid) := acc
        let tmp := freshAvoid s!"_sub_{v}" avoid
        let ty <- holTermTyInChecked 1024 none e
        .ok (items ++ [(v, tmp, ty, e)], tmp :: avoid))
      ([], baseAvoid)
  let t1 <- staged.foldlM (fun cur (v, tmp, ty, _) => substTermChecked fuel v (.var tmp ty) cur) t
  staged.foldlM (fun cur (_, tmp, _, e) => substTermChecked fuel tmp e cur) t1

/-- Fail-closed alpha-equivalence between two `HolTerm`s (up to bound-variable renaming).
    Compares `.floatLit` by exact finite IEEE value (`-0.0 == 0.0`, rejects `NaN`/`Inf`). -/
def alphaEqChecked (fuel : Nat) (t1 t2 : HolTerm) : Except String Bool :=
  match fuel with
  | 0 => .error "HOL kernel: alpha-equivalence depth exceeded"
  | fuel' + 1 =>
    match t1, t2 with
    | .var n1 ty1, .var n2 ty2 => .ok (n1 == n2 && ty1 == ty2)
    | .const n1 ty1, .const n2 ty2 => .ok (n1 == n2 && ty1 == ty2)
    | .boolLit b1, .boolLit b2 => .ok (b1 == b2)
    | .charLit c1, .charLit c2 => .ok (c1 == c2)
    | .intLit n1, .intLit n2 => .ok (n1 == n2)
    | .strLit s1, .strLit s2 => .ok (s1 == s2)
    | .floatLit _ v1, .floatLit _ v2 =>
      .ok (!(v1.isNaN || v1.isInf || v2.isNaN || v2.isInf) && v1 == v2)
    | .app f1 a1, .app f2 a2 | .eq f1 a1, .eq f2 a2
    | .and f1 a1, .and f2 a2 | .or f1 a1, .or f2 a2 | .imp f1 a1, .imp f2 a2
    | .add f1 a1, .add f2 a2 | .sub f1 a1, .sub f2 a2 | .mul f1 a1, .mul f2 a2
    | .ediv f1 a1, .ediv f2 a2 | .emod f1 a1, .emod f2 a2
    | .lt f1 a1, .lt f2 a2 | .le f1 a1, .le f2 a2 => do
      let b1 <- alphaEqChecked fuel' f1 f2
      if !b1 then .ok false else alphaEqChecked fuel' a1 a2
    | .not a1, .not a2 | .neg a1, .neg a2 => alphaEqChecked fuel' a1 a2
    | .ite c1 x1 y1, .ite c2 x2 y2 => do
      let bc <- alphaEqChecked fuel' c1 c2
      if !bc then .ok false
      else do
        let bx <- alphaEqChecked fuel' x1 x2
        if !bx then .ok false else alphaEqChecked fuel' y1 y2
    | .lam v1 ty1 b1, .lam v2 ty2 b2
    | .forall v1 ty1 b1, .forall v2 ty2 b2
    | .exists v1 ty1 b1, .exists v2 ty2 b2 =>
      if ty1 != ty2 then .ok false
      else if v1 == v2 then alphaEqChecked fuel' b1 b2
      else do
        let f1 <- freeVarNamesChecked 1024 b1
        let f2 <- freeVarNamesChecked 1024 b2
        let avoid := v1 :: v2 :: f1 ++ f2
        let fresh := freshAvoid "_a" avoid
        let r1 <- substTermChecked 1024 v1 (.var fresh ty1) b1
        let r2 <- substTermChecked 1024 v2 (.var fresh ty2) b2
        alphaEqChecked fuel' r1 r2
    | .ctorApp a1 c1 args1 ty1, .ctorApp a2 c2 args2 ty2 =>
      if a1 != a2 || c1 != c2 || ty1 != ty2 || args1.length != args2.length then .ok false
      else
        (args1.zip args2).foldlM (fun acc (x, y) =>
          if !acc then .ok false else alphaEqChecked fuel' x y) true
    | .matchCtor s1 a1 arms1 ty1, .matchCtor s2 a2 arms2 ty2 =>
      if a1 != a2 || ty1 != ty2 || arms1.length != arms2.length then .ok false
      else do
        let bs <- alphaEqChecked fuel' s1 s2
        if !bs then .ok false
        else
          (arms1.zip arms2).foldlM (fun acc ((c1, ps1, b1), (c2, ps2, b2)) =>
            if !acc then .ok false
            else if c1 != c2 || ps1.length != ps2.length then .ok false
            else if !(ps1.zip ps2).all (fun ((_, ty1'), (_, ty2')) => ty1' == ty2') then .ok false
            else if ps1 == ps2 then alphaEqChecked fuel' b1 b2
            else do
              let f1 <- freeVarNamesChecked 1024 b1
              let f2 <- freeVarNamesChecked 1024 b2
              let baseAvoid := ps1.map Prod.fst ++ ps2.map Prod.fst ++ f1 ++ f2
              let (b1', b2', _) <-
                (ps1.zip ps2).foldlM
                  (fun (st : HolTerm × HolTerm × List String) ((n1, ty1'), (n2, _)) => do
                    let (cur1, cur2, avoid) := st
                    let fresh := freshAvoid "_m" avoid
                    let c1' <- substTermChecked 1024 n1 (.var fresh ty1') cur1
                    let c2' <- substTermChecked 1024 n2 (.var fresh ty1') cur2
                    .ok (c1', c2', fresh :: avoid))
                  (b1, b2, baseAvoid)
              alphaEqChecked fuel' b1' b2') true
    | _, _ => .ok false

/-- Fail-safe Bool wrapper (returns `false` on fuel exhaustion — never falsely equates). -/
def alphaEq (fuel : Nat) (t1 t2 : HolTerm) : Bool :=
  match alphaEqChecked fuel t1 t2 with
  | .ok b => b
  | .error _ => false

/-!
## Opaque LCF Theorem Type (`Thm`)

`Thm.mk` is `private` to `Xylem.Core.HolKernel`: no code outside this file can construct a `Thm`
except by calling the verified primitive inference rules below.
-/

structure Thm where
  private mk ::
  hyps : List HolTerm
  concl : HolTerm
  deriving Repr

def unionHyps (a b : List HolTerm) : List HolTerm :=
  b.foldl (fun acc h => if acc.any (fun x => alphaEq 1024 x h) then acc else acc ++ [h]) a

def removeHyp (target : HolTerm) (hs : List HolTerm) : List HolTerm :=
  hs.filter (fun h => !(alphaEq 1024 h target))

/-! ### Primitive LCF Inference Rules -/

def Thm.assume (p : HolTerm) : Except String Thm := do
  let ty <- holTermWellTyped none p
  if ty == .bool then .ok (Thm.mk [p] p)
  else .error s!"Thm.assume: term is not Bool: {p.render}"

def Thm.refl (t : HolTerm) : Except String Thm := do
  let _ <- holTermWellTyped none t
  .ok (Thm.mk [] (.eq t t))

/-- Bijectively qualify module-local constant names (`c` in `localConsts` -> `modName.c`) inside
    a `HolTerm`. Preserves types, variables, builtins, and alpha-equivalence. -/
def renameHolConstsChecked (fuel : Nat) (modName : String) (localConsts : List String)
    (t : HolTerm) : Except String HolTerm :=
  match fuel with
  | 0 => .error "HOL kernel: constant qualification depth exceeded"
  | fuel' + 1 =>
    let go := renameHolConstsChecked fuel' modName localConsts
    match t with
    | .var _ _ | .intLit _ | .boolLit _ | .charLit _ | .strLit _ | .floatLit _ _ => .ok t
    | .const n ty =>
      if localConsts.contains n then .ok (.const s!"{modName}.{n}" ty)
      else .ok t
    | .app f a => do .ok (.app (<- go f) (<- go a))
    | .lam v vt b => do .ok (.lam v vt (<- go b))
    | .eq l r => do .ok (.eq (<- go l) (<- go r))
    | .not p => do .ok (.not (<- go p))
    | .and l r => do .ok (.and (<- go l) (<- go r))
    | .or l r => do .ok (.or (<- go l) (<- go r))
    | .imp l r => do .ok (.imp (<- go l) (<- go r))
    | .ite c x y => do .ok (.ite (<- go c) (<- go x) (<- go y))
    | .forall v vt b => do .ok (.forall v vt (<- go b))
    | .exists v vt b => do .ok (.exists v vt (<- go b))
    | .add l r => do .ok (.add (<- go l) (<- go r))
    | .sub l r => do .ok (.sub (<- go l) (<- go r))
    | .mul l r => do .ok (.mul (<- go l) (<- go r))
    | .ediv l r => do .ok (.ediv (<- go l) (<- go r))
    | .emod l r => do .ok (.emod (<- go l) (<- go r))
    | .neg a => do .ok (.neg (<- go a))
    | .lt l r => do .ok (.lt (<- go l) (<- go r))
    | .le l r => do .ok (.le (<- go l) (<- go r))
    | .ctorApp adt cn args ty => do
      let args' <- args.mapM go
      .ok (.ctorApp adt cn args' ty)
    | .matchCtor s adt arms rty => do
      let s' <- go s
      let arms' <- arms.mapM fun (cn, ps, b) => do
        .ok (cn, ps, <- go b)
      .ok (.matchCtor s' adt arms' rty)

/-- LCF-sound module-boundary constant qualification for exporting a closed (zero-hypothesis)
    proved theorem across module boundaries (`c` -> `modName.c` for module-local dot-free
    constants `c`, a pure injective renaming of uninterpreted/defined signature constants). -/
def Thm.qualifyModuleConsts (modName : String) (localConsts : List String) (th : Thm) :
    Except String Thm := do
  if !th.hyps.isEmpty then
    .error "Thm.qualifyModuleConsts: cannot export theorem with undischarged hypotheses"
  else if modName.isEmpty || localConsts.any (fun c => c.contains '.') then
    .error "Thm.qualifyModuleConsts: local constants must be dot-free module-local names"
  else
    let concl' <- renameHolConstsChecked 1024 modName localConsts th.concl
    .ok (Thm.mk [] concl')

def Thm.sym (th : Thm) : Except String Thm :=
  match th.concl with
  | .eq l r => .ok (Thm.mk th.hyps (.eq r l))
  | _ => .error s!"Thm.sym: expected equality theorem, got {th.concl.render}"

def Thm.trans (th1 th2 : Thm) : Except String Thm :=
  match th1.concl, th2.concl with
  | .eq a b1, .eq b2 c => do
    let eqMid <- alphaEqChecked 1024 b1 b2
    if !eqMid then
      .error s!"Thm.trans: middle terms do not match ({b1.render} vs {b2.render})"
    else do
      let hyps := unionHyps th1.hyps th2.hyps
      let _ <- checkConsistentVarTypes 1024 (.eq a c :: hyps)
      .ok (Thm.mk hyps (.eq a c))
  | _, _ => .error "Thm.trans: expected two equality theorems"

def Thm.mp (thImp thArg : Thm) : Except String Thm :=
  match thImp.concl with
  | .imp p q => do
    let eqAnt <- alphaEqChecked 1024 p thArg.concl
    if !eqAnt then
      .error s!"Thm.mp: antecedent `{p.render}` does not match `{thArg.concl.render}`"
    else do
      let hyps := unionHyps thImp.hyps thArg.hyps
      let _ <- checkConsistentVarTypes 1024 (q :: hyps)
      .ok (Thm.mk hyps q)
  | _ => .error s!"Thm.mp: expected implication, got {thImp.concl.render}"

def Thm.impIntro (p : HolTerm) (th : Thm) : Except String Thm := do
  let ty <- holTermWellTyped none p
  if ty != .bool then .error s!"Thm.impIntro: hypothesis is not Bool: {p.render}"
  else do
    let hyps := removeHyp p th.hyps
    let concl := HolTerm.imp p th.concl
    let _ <- checkConsistentVarTypes 1024 (concl :: hyps)
    .ok (Thm.mk hyps concl)

def Thm.eqMp (thEq thP : Thm) : Except String Thm :=
  match thEq.concl with
  | .eq p q => do
    let eqLhs <- alphaEqChecked 1024 p thP.concl
    if !eqLhs then
      .error s!"Thm.eqMp: LHS `{p.render}` does not match `{thP.concl.render}`"
    else do
      let hyps := unionHyps thEq.hyps thP.hyps
      let _ <- checkConsistentVarTypes 1024 (q :: hyps)
      .ok (Thm.mk hyps q)
  | _ => .error "Thm.eqMp: expected equality theorem"

def Thm.truthIntro : Thm :=
  Thm.mk [] (.boolLit true)

def Thm.exFalso (th : Thm) (goal : HolTerm) : Except String Thm := do
  let isFalse <- alphaEqChecked 1024 th.concl (.boolLit false)
  let ty <- holTermWellTyped none goal
  if isFalse && ty == .bool then do
    let _ <- checkConsistentVarTypes 1024 (goal :: th.hyps)
    .ok (Thm.mk th.hyps goal)
  else .error "Thm.exFalso: requires False theorem and Bool goal"

def Thm.conjIntro (th1 th2 : Thm) : Except String Thm := do
  let hyps := unionHyps th1.hyps th2.hyps
  let concl := HolTerm.and th1.concl th2.concl
  let ty <- holTermWellTyped none concl
  if ty != .bool then .error "Thm.conjIntro: conjuncts must have type Bool"
  else do
    let _ <- checkConsistentVarTypes 1024 (concl :: hyps)
    .ok (Thm.mk hyps concl)

def Thm.conjLeft (th : Thm) : Except String Thm :=
  match th.concl with
  | .and l _ => .ok (Thm.mk th.hyps l)
  | _ => .error "Thm.conjLeft: expected conjunction"

def Thm.conjRight (th : Thm) : Except String Thm :=
  match th.concl with
  | .and _ r => .ok (Thm.mk th.hyps r)
  | _ => .error "Thm.conjRight: expected conjunction"

def Thm.disjIntroLeft (th : Thm) (q : HolTerm) : Except String Thm := do
  let ty <- holTermWellTyped none q
  if ty != .bool then .error "Thm.disjIntroLeft: right disjunct is not Bool"
  else do
    let concl := HolTerm.or th.concl q
    let _ <- checkConsistentVarTypes 1024 (concl :: th.hyps)
    .ok (Thm.mk th.hyps concl)

def Thm.disjIntroRight (p : HolTerm) (th : Thm) : Except String Thm := do
  let ty <- holTermWellTyped none p
  if ty != .bool then .error "Thm.disjIntroRight: left disjunct is not Bool"
  else do
    let concl := HolTerm.or p th.concl
    let _ <- checkConsistentVarTypes 1024 (concl :: th.hyps)
    .ok (Thm.mk th.hyps concl)

def Thm.byCases (cond : HolTerm) (thT thF : Thm) : Except String Thm := do
  let ty <- holTermWellTyped none cond
  if ty != .bool then .error "Thm.byCases: split condition is not Bool"
  else do
    let eqConcl <- alphaEqChecked 1024 thT.concl thF.concl
    if !eqConcl then
      .error s!"Thm.byCases: branch conclusions differ (`{thT.concl.render}` vs `{thF.concl.render}`)"
    else do
      let hT := removeHyp cond thT.hyps
      let hF := removeHyp (.not cond) thF.hyps
      let hyps := unionHyps hT hF
      let _ <- checkConsistentVarTypes 1024 (thT.concl :: hyps)
      .ok (Thm.mk hyps thT.concl)

def Thm.forallIntro (v : String) (vty : HolTy) (th : Thm) : Except String Thm := do
  let concl := HolTerm.forall v vty th.concl
  let cty <- holTermWellTyped none concl
  if cty != .bool then .error "Thm.forallIntro: conclusion must have type Bool"
  else do
    let hypFvs <- checkConsistentVarTypes 1024 th.hyps
    if hypFvs.any (fun (k, _) => k == v) then
      .error s!"Thm.forallIntro: variable `{v}` occurs free in active hypotheses"
    else do
      let _ <- checkConsistentVarTypes 1024 (concl :: th.hyps)
      .ok (Thm.mk th.hyps concl)

def Thm.forallElim (arg : HolTerm) (th : Thm) : Except String Thm :=
  match th.concl with
  | .forall v vty body => do
    let aty <- holTermWellTyped none arg
    if aty != vty then
      .error s!"Thm.forallElim: argument `{arg.render}` does not have type `{vty.render}`"
    else do
      let instBody <- substTermChecked 1024 v arg body
      let bty <- holTermWellTyped none instBody
      if bty != .bool then .error "Thm.forallElim: instantiated body is not Bool"
      else do
        let _ <- checkConsistentVarTypes 1024 (instBody :: th.hyps)
        .ok (Thm.mk th.hyps instBody)
  | _ => .error s!"Thm.forallElim: expected universal quantifier, got {th.concl.render}"

def Thm.existsIntro (v : String) (vty : HolTy) (body witness : HolTerm) (th : Thm) :
    Except String Thm := do
  let wty <- holTermWellTyped none witness
  if wty != vty then
    .error s!"Thm.existsIntro: witness `{witness.render}` does not have type `{vty.render}`"
  else do
    let exTerm := HolTerm.exists v vty body
    let exTy <- holTermWellTyped none exTerm
    if exTy != .bool then
      .error "Thm.existsIntro: existential body must have type Bool"
    else do
      let instBody <- substTermChecked 1024 v witness body
      let eqInst <- alphaEqChecked 1024 th.concl instBody
      if !eqInst then
        .error "Thm.existsIntro: theorem conclusion does not match substituted existential body"
      else do
        let _ <- checkConsistentVarTypes 1024 (exTerm :: th.hyps)
        .ok (Thm.mk th.hyps exTerm)

/-- Type variables of `ty` (fail-closed: `none` when fuel runs out). -/
def holTyVars? (fuel : Nat) (ty : HolTy) : Option (List String) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let all (tys : List HolTy) : Option (List String) :=
      tys.foldlM (fun acc t => (holTyVars? fuel' t).map (acc ++ ·)) []
    match ty with
    | .tvar n => some [n]
    | .array e | .arena e => holTyVars? fuel' e
    | .tuple es | .adt _ es => all es
    | .arrow a b => all [a, b]
    | _ => some []

/-- Does every type inside `t` use only type variables from `allowed`? (`false` when fuel runs out.) -/
def termTyVarsWithin (allowed : List String) (fuel : Nat) (t : HolTerm) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    let go := termTyVarsWithin allowed fuel'
    let okTy (ty : HolTy) : Bool :=
      match holTyVars? 64 ty with | some vs => vs.all allowed.contains | none => false
    match t with
    | .var _ ty | .const _ ty => okTy ty
    | .boolLit _ | .charLit _ | .intLit _ | .strLit _ | .floatLit _ _ => true
    | .lam _ ty b | .forall _ ty b | .exists _ ty b => okTy ty && go b
    | .not a | .neg a => go a
    | .app a b | .eq a b | .and a b | .or a b | .imp a b | .add a b | .sub a b | .mul a b
    | .ediv a b | .emod a b | .lt a b | .le a b => go a && go b
    | .ite a b c => go a && go b && go c
    | .ctorApp _ _ args ty => okTy ty && args.all go
    | .matchCtor s _ arms ty =>
      okTy ty && go s && arms.all (fun (_, ps, b) => ps.all (fun (_, pt) => okTy pt) && go b)

/-- Unfold a registered pure functional definition `fn args = body[params := args]`.
    - Enforces distinct param names, theory-aware body well-typedness, and zero unbound free vars.
    - Refuses a definition whose body or precondition mentions a type variable that its own type does not.
      `one () : Bool = (forall (x y : a). x = y)` holds for a one-value type and fails for `Int`, so
      `Thm.typeInst` would turn its equation into two contradictory ones about the same constant.
    - For `requires`-guarded recursive (`decreases`) functions (`defn.precond? = some pre`),
      attaches `[pre[params := args]]` as a theorem hypothesis so recursive definitions can
      NEVER be unfolded outside their proven terminating domain! -/
def Thm.defUnfold (thy : HolTheory) (fnName : String) (args : List HolTerm) : Except String Thm :=
  match thy.findDef fnName with
  | none => .error s!"Thm.defUnfold: unknown definition `{fnName}`"
  | some defn =>
    let paramNames := defn.params.map Prod.fst
    if hasDupNames paramNames then
      .error s!"Thm.defUnfold: definition `{fnName}` has duplicate parameter names"
    else if args.length != defn.params.length then
      .error s!"Thm.defUnfold: `{fnName}` expects {defn.params.length} arg(s), got {args.length}"
    else do
      let bodyTy <- holTermWellTyped (some thy) defn.body
      if bodyTy != defn.retTy then
        .error s!"Thm.defUnfold: definition `{fnName}` body type does not match return type"
      else do
        let sigVars <-
          match holTyVars? 64 (.tuple (defn.retTy :: defn.params.map Prod.snd)) with
          | some vs => .ok vs
          | none => .error s!"Thm.defUnfold: signature of `{fnName}` is nested too deeply"
        if !(termTyVarsWithin sigVars 1024 defn.body && defn.precond?.all (termTyVarsWithin sigVars 1024)) then
          throw s!"Thm.defUnfold: definition `{fnName}` uses a type that its signature does not determine (add a type annotation)"
        let bodyFvs <- freeVarTypesChecked 1024 defn.body
        for (fv, fty) in bodyFvs do
          match defn.params.find? (fun (pn, _) => pn == fv) with
          | none => throw s!"Thm.defUnfold: definition `{fnName}` body has unbound free variable `{fv}`"
          | some (_, pty) =>
            if pty != fty then
              throw s!"Thm.defUnfold: definition `{fnName}` body uses param `{fv}` at wrong type"
        for ((_, pty), a) in defn.params.zip args do
          let aty <- holTermWellTyped (some thy) a
          if aty != pty then
            throw s!"Thm.defUnfold: argument type mismatch unfolding `{fnName}`"
        let fnTy := defn.params.foldr (fun (_, pty) acc => HolTy.arrow pty acc) defn.retTy
        let lhs := HolTerm.mkAppChain (.const fnName fnTy) args
        let bindings := paramNames.zip args
        let rhs <- substManyChecked 1024 bindings defn.body
        let hyps <-
          match defn.precond? with
          | none => .ok []
          | some pre => do
            let preTy <- holTermWellTyped (some thy) pre
            if preTy != .bool then
              .error s!"Thm.defUnfold: precondition of `{fnName}` is not Bool"
            else do
              let preFvs <- freeVarTypesChecked 1024 pre
              for (fv, fty) in preFvs do
                match defn.params.find? (fun (pn, _) => pn == fv) with
                | none => throw s!"Thm.defUnfold: precondition of `{fnName}` has unbound variable `{fv}`"
                | some (_, pty) =>
                  if pty != fty then
                    throw s!"Thm.defUnfold: precondition of `{fnName}` uses param `{fv}` at wrong type"
              let instPre <- substManyChecked 1024 bindings pre
              .ok [instPre]
        let _ <- checkConsistentVarTypes 1024 (.eq lhs rhs :: hyps)
        .ok (Thm.mk hyps (.eq lhs rhs))

/-- Beta reduction `((\v : T. body) arg) = body[v := arg]` (fail-closed scoped typing & subst). -/
def Thm.beta (v : String) (vty : HolTy) (body arg : HolTerm) : Except String Thm := do
  let redex := HolTerm.app (.lam v vty body) arg
  let _ <- holTermWellTyped none redex
  let rhs <- substTermChecked 1024 v arg body
  let _ <- holTermWellTyped none (.eq redex rhs)
  .ok (Thm.mk [] (.eq redex rhs))

/-- `if True then t else f = t` and `if False then t else f = f`. -/
def Thm.iteTrue (t f : HolTerm) : Except String Thm := do
  let lhs := HolTerm.ite (.boolLit true) t f
  let _ <- holTermWellTyped none lhs
  .ok (Thm.mk [] (.eq lhs t))

def Thm.iteFalse (t f : HolTerm) : Except String Thm := do
  let lhs := HolTerm.ite (.boolLit false) t f
  let _ <- holTermWellTyped none lhs
  .ok (Thm.mk [] (.eq lhs f))

/-- Theory-validated pattern-match reduction on a concrete ADT/tuple constructor:
    `(match C a1 .. ak with ... | C x1 .. xk => body) = body[x_i := a_i]`. -/
def Thm.matchReduce (thy : HolTheory) (t : HolTerm) : Except String Thm :=
  match t with
  | .matchCtor (.ctorApp adt1 cname args _) adt2 arms resTy =>
    if adt1 != adt2 then .error "Thm.matchReduce: ADT mismatch"
    else do
      let tTy <- holTermWellTyped (some thy) t
      if tTy != resTy then .error "Thm.matchReduce: ill-typed match expression"
      else
        match arms.find? (fun (cn, _, _) => cn == cname) with
        | none => .error s!"Thm.matchReduce: constructor `{cname}` not found in match arms"
        | some (_, params, body) =>
          let paramNames := params.map Prod.fst
          if hasDupNames paramNames then
            .error s!"Thm.matchReduce: duplicate binder in arm `{cname}`"
          else if params.length != args.length then
            .error s!"Thm.matchReduce: arity mismatch for `{cname}`"
          else do
            for ((_, pty), a) in params.zip args do
              let aty <- holTermWellTyped (some thy) a
              if aty != pty then
                throw s!"Thm.matchReduce: constructor arg type mismatch for `{cname}`"
            let rhs <- substManyChecked 1024 (paramNames.zip args) body
            let _ <- holTermWellTyped (some thy) (.eq t rhs)
            .ok (Thm.mk [] (.eq t rhs))
  | _ => .error "Thm.matchReduce: scrutinee is not a constructor application"

/-- Fail-closed congruence validation for `Thm.rewriteTerm` (zero fuel-0 free-var truncation!). -/
private def isCongruentRewriteChecked (fuel : Nat) (lhs rhs : HolTerm)
    (lhsFvs rhsFvs : List String) (t1 t2 : HolTerm) : Except String Bool :=
  match fuel with
  | 0 => .error "Thm.rewriteTerm: congruence depth exceeded"
  | fuel' + 1 => do
    if <- alphaEqChecked 1024 t1 t2 then .ok true
    else if (<- alphaEqChecked 1024 t1 lhs) && (<- alphaEqChecked 1024 t2 rhs) then .ok true
    else
      match t1, t2 with
      | .app f1 a1, .app f2 a2 | .eq f1 a1, .eq f2 a2
      | .and f1 a1, .and f2 a2 | .or f1 a1, .or f2 a2 | .imp f1 a1, .imp f2 a2
      | .add f1 a1, .add f2 a2 | .sub f1 a1, .sub f2 a2 | .mul f1 a1, .mul f2 a2
      | .ediv f1 a1, .ediv f2 a2 | .emod f1 a1, .emod f2 a2
      | .lt f1 a1, .lt f2 a2 | .le f1 a1, .le f2 a2 => do
        let b1 <- isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs f1 f2
        if !b1 then .ok false else isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs a1 a2
      | .not a1, .not a2 | .neg a1, .neg a2 =>
        isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs a1 a2
      | .ite c1 x1 y1, .ite c2 x2 y2 => do
        let bc <- isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs c1 c2
        if !bc then .ok false
        else do
          let bx <- isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs x1 x2
          if !bx then .ok false else isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs y1 y2
      | .ctorApp adt1 cn1 as1 ty1, .ctorApp adt2 cn2 as2 ty2 =>
        if adt1 != adt2 || cn1 != cn2 || ty1 != ty2 || as1.length != as2.length then .ok false
        else
          (as1.zip as2).foldlM (fun acc (x, y) =>
            if !acc then .ok false else isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs x y) true
      | .matchCtor s1 adt1 arms1 ty1, .matchCtor s2 adt2 arms2 ty2 =>
        if adt1 != adt2 || ty1 != ty2 || arms1.length != arms2.length then .ok false
        else do
          let bs <- isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs s1 s2
          if !bs then .ok false
          else
            (arms1.zip arms2).foldlM (fun acc ((c1, ps1, b1), (c2, ps2, b2)) => do
              if !acc then .ok false
              else if c1 != c2 || ps1 != ps2 then .ok false
              else if <- alphaEqChecked 1024 b1 b2 then .ok true
              else
                let pNames := ps1.map Prod.fst
                let noCapture := pNames.all (fun p => !lhsFvs.contains p && !rhsFvs.contains p)
                if !noCapture then .ok false
                else isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs b1 b2) true
      | .lam v1 ty1 b1, .lam v2 ty2 b2
      | .forall v1 ty1 b1, .forall v2 ty2 b2
      | .exists v1 ty1 b1, .exists v2 ty2 b2 => do
        if v1 != v2 || ty1 != ty2 then .ok false
        else if <- alphaEqChecked 1024 b1 b2 then .ok true
        else
          let noCapture := !lhsFvs.contains v1 && !rhsFvs.contains v1
          if !noCapture then .ok false
          else isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs b1 b2
      | _, _ => .ok false

/-- Congruence substitution: given `Γ ⊢ lhs = rhs`, if `replaced` is a valid capture-free
    congruent rewrite of `target`, produce `Γ ⊢ target = replaced`. -/
def Thm.rewriteTerm (thEq : Thm) (target replaced : HolTerm) : Except String Thm :=
  match thEq.concl with
  | .eq lhs rhs => do
    let ty1 <- holTermWellTyped none target
    let ty2 <- holTermWellTyped none replaced
    if ty1 != ty2 then
      .error "Thm.rewriteTerm: target and replacement types do not match"
    else do
      let lhsFvs <- freeVarNamesChecked 1024 lhs
      let rhsFvs <- freeVarNamesChecked 1024 rhs
      let okCong <- isCongruentRewriteChecked 1024 lhs rhs lhsFvs rhsFvs target replaced
      if !okCong then
        .error "Thm.rewriteTerm: replacement is not a valid congruent rewrite"
      else do
        let _ <- checkConsistentVarTypes 1024 (.eq target replaced :: thEq.hyps)
        .ok (Thm.mk thEq.hyps (.eq target replaced))
  | _ => .error "Thm.rewriteTerm: expected equality theorem"

/-- Structural induction over any strictly-positive registered ADT in `HolTheory`.
    Each branch `(ctorName, argVars, th)` must prove `goal[var := C argVars]` using only
    outer hypotheses plus inductive hypotheses `goal[var := arg_i]` for recursive fields
    of type `adtTy`, with `argVars` distinct and fresh w.r.t. BOTH `outerHyps` AND
    `freeVars(goal) \ {varName}`! -/
def Thm.adtInduction (thy : HolTheory) (adtName : String) (adtArgs : List HolTy)
    (varName : String) (goal : HolTerm) (outerHyps : List HolTerm)
    (branches : List (String × List (String × HolTy) × Thm)) : Except String Thm :=
  if hasDupNames (thy.adts.map (·.name)) then
    .error "Thm.adtInduction: theory contains duplicate ADT names"
  else
  match thy.findAdt adtName with
  | none => .error s!"Thm.adtInduction: unknown ADT `{adtName}`"
  | some adtDef =>
    let adtTy := HolTy.adt adtName adtArgs
    if hasDupNames (adtDef.ctors.map (·.name)) then
      .error s!"Thm.adtInduction: ADT `{adtName}` contains duplicate constructor names"
    else if !adtIsStrictlyPositive thy adtName adtDef then
      .error s!"Thm.adtInduction: ADT `{adtName}` is not strictly positive"
    else if !adtIsInhabited thy adtName adtArgs then
      .error s!"Thm.adtInduction: ADT `{adtName}` is not provably inhabited"
    else if adtArgs.length != adtDef.typeParams.length then
      .error s!"Thm.adtInduction: ADT `{adtName}` expects {adtDef.typeParams.length} type arg(s), got {adtArgs.length}"
    else if hasDupNames (branches.map (fun (cn, _, _) => cn)) then
      .error s!"Thm.adtInduction: duplicate branch constructor in induction on `{adtName}`"
    else do
      let gTy <- holTermWellTyped (some thy) goal
      if gTy != .bool then
        .error "Thm.adtInduction: induction goal must have type Bool"
      else do
        for oh in outerHyps do
          let ohTy <- holTermWellTyped (some thy) oh
          if ohTy != .bool then
            throw s!"Thm.adtInduction: outer hypothesis `{oh.render}` must have type Bool"
        let goalFvTypes <- freeVarTypesChecked 1024 goal
        match goalFvTypes.find? (fun (k, _) => k == varName) with
        | some (_, vt) =>
          if vt != adtTy then
            throw s!"Thm.adtInduction: induction variable `{varName}` has type `{vt.render}` in goal, expected `{adtTy.render}`"
        | none => pure ()
        let outerFvTypes <- checkConsistentVarTypes 1024 outerHyps
        if outerFvTypes.any (fun (k, _) => k == varName) then
          throw s!"Thm.adtInduction: induction variable `{varName}` occurs free in outer hypotheses"
        let goalOtherFvs := (goalFvTypes.map Prod.fst).filter (· != varName)
        let outerFvNames := outerFvTypes.map Prod.fst
        let tyEnv := adtDef.typeParams.zip adtArgs
        for cdef in adtDef.ctors do
          match branches.find? (fun (cn, _, _) => cn == cdef.name) with
          | none => throw s!"Thm.adtInduction: missing induction branch for constructor `{cdef.name}`"
          | some (_, argVars, brThm) =>
            let instFieldTys <- cdef.fieldTys.mapM (substHolTyChecked 64 tyEnv)
            let argNames := argVars.map Prod.fst
            if argVars.length != instFieldTys.length then
              throw s!"Thm.adtInduction: branch `{cdef.name}` expects {instFieldTys.length} field(s), got {argVars.length}"
            else if hasDupNames argNames then
              throw s!"Thm.adtInduction: branch `{cdef.name}` has duplicate constructor variable name"
            else if !(argVars.zip instFieldTys).all (fun ((_, vt), ft) => vt == ft) then
              throw s!"Thm.adtInduction: branch `{cdef.name}` field types do not match constructor signature"
            else if argNames.any (fun an => outerFvNames.contains an) then
              throw s!"Thm.adtInduction: constructor variable in branch `{cdef.name}` clashes with outer hypotheses"
            else if argNames.any (fun an => goalOtherFvs.contains an) then
              throw s!"Thm.adtInduction: constructor variable in branch `{cdef.name}` clashes with free variable in induction goal"
            else do
              let ctorTerm := HolTerm.ctorApp adtName cdef.name (argVars.map (fun (n, t) => .var n t)) adtTy
              let expectedConcl <- substTermChecked 1024 varName ctorTerm goal
              let eqConcl <- alphaEqChecked 1024 brThm.concl expectedConcl
              if !eqConcl then
                throw s!"Thm.adtInduction: branch `{cdef.name}` proved `{brThm.concl.render}`, expected `{expectedConcl.render}`"
              else do
                let indHyps <- argVars.foldlM (fun acc (an, aty) =>
                  if aty == adtTy then do
                    let ih <- substTermChecked 1024 varName (.var an aty) goal
                    .ok (acc ++ [ih])
                  else .ok acc) []
                let allowedHyps := unionHyps outerHyps indHyps
                let allAllowed <- brThm.hyps.foldlM (fun ok h =>
                  if !ok then .ok false
                  else allowedHyps.foldlM (fun found a =>
                    if found then .ok true else alphaEqChecked 1024 h a) false) true
                if !allAllowed then
                  throw s!"Thm.adtInduction: branch `{cdef.name}` uses undischarged extra hypothesis"
        if branches.length != adtDef.ctors.length then
          throw s!"Thm.adtInduction: induction on `{adtName}` has {branches.length} branch(es), expected {adtDef.ctors.length}"
        let concl := HolTerm.forall varName adtTy goal
        let _ <- checkConsistentVarTypes 1024 (concl :: outerHyps)
        .ok (Thm.mk outerHyps concl)

/-- Fail-closed type-variable substitution across a `HolTerm` (`α := T`). -/
def substTermTyChecked (fuel : Nat) (tyEnv : List (String × HolTy)) (t : HolTerm) :
    Except String HolTerm :=
  match fuel with
  | 0 => .error "HOL kernel: type instantiation depth exceeded"
  | fuel' + 1 =>
    let go := substTermTyChecked fuel' tyEnv
    let goTy := substHolTyChecked 64 tyEnv
    match t with
    | .var n ty => do .ok (.var n (<- goTy ty))
    | .const n ty => do .ok (.const n (<- goTy ty))
    | .boolLit _ | .charLit _ | .intLit _ | .strLit _ | .floatLit _ _ => .ok t
    | .app f a => do .ok (.app (<- go f) (<- go a))
    | .lam v vt b => do .ok (.lam v (<- goTy vt) (<- go b))
    | .eq l r => do .ok (.eq (<- go l) (<- go r))
    | .not p => do .ok (.not (<- go p))
    | .and l r => do .ok (.and (<- go l) (<- go r))
    | .or l r => do .ok (.or (<- go l) (<- go r))
    | .imp l r => do .ok (.imp (<- go l) (<- go r))
    | .ite c t1 t2 => do .ok (.ite (<- go c) (<- go t1) (<- go t2))
    | .forall v vt b => do .ok (.forall v (<- goTy vt) (<- go b))
    | .exists v vt b => do .ok (.exists v (<- goTy vt) (<- go b))
    | .add l r => do .ok (.add (<- go l) (<- go r))
    | .sub l r => do .ok (.sub (<- go l) (<- go r))
    | .mul l r => do .ok (.mul (<- go l) (<- go r))
    | .ediv l r => do .ok (.ediv (<- go l) (<- go r))
    | .emod l r => do .ok (.emod (<- go l) (<- go r))
    | .neg a => do .ok (.neg (<- go a))
    | .lt l r => do .ok (.lt (<- go l) (<- go r))
    | .le l r => do .ok (.le (<- go l) (<- go r))
    | .ctorApp adt cn args ty => do
      let args' <- args.mapM go
      .ok (.ctorApp adt cn args' (<- goTy ty))
    | .matchCtor s adt arms rty => do
      let s' <- go s
      let arms' <- arms.mapM fun (cn, ps, b) => do
        let ps' <- ps.mapM fun (pn, pt) => do .ok (pn, <- goTy pt)
        .ok (cn, ps', <- go b)
      .ok (.matchCtor s' adt arms' (<- goTy rty))

/-- Disjunction elimination (`∨E`): given `Γ ⊢ P ∨ Q`, `Δ1, P ⊢ G`, and `Δ2, Q ⊢ G`,
    produce `Γ ∪ (Δ1 \ {P}) ∪ (Δ2 \ {Q}) ⊢ G`. -/
def Thm.disjElim (thOr thL thR : Thm) : Except String Thm :=
  match thOr.concl with
  | .or p q => do
    let eqG <- alphaEqChecked 1024 thL.concl thR.concl
    if !eqG then
      .error s!"Thm.disjElim: branch conclusions differ (`{thL.concl.render}` vs `{thR.concl.render}`)"
    else do
      let hL := removeHyp p thL.hyps
      let hR := removeHyp q thR.hyps
      let hyps := unionHyps thOr.hyps (unionHyps hL hR)
      let _ <- checkConsistentVarTypes 1024 (thL.concl :: hyps)
      .ok (Thm.mk hyps thL.concl)
  | _ => .error s!"Thm.disjElim: expected disjunction theorem, got `{thOr.concl.render}`"

/-- Existential elimination (`∃E`): given `Γ ⊢ ∃ x : T. P(x)` and `Δ, P(v) ⊢ G` where fresh
    eigenvariable `v` does not occur free in `thEx`, `G`, or `Δ \ {P(v)}`, produce
    `Γ ∪ (Δ \ {P(v)}) ⊢ G`. -/
def Thm.existsElim (v : String) (vty : HolTy) (thEx thBody : Thm) : Except String Thm :=
  match thEx.concl with
  | .exists origV origTy body =>
    if origTy != vty then
      .error s!"Thm.existsElim: witness type `{vty.render}` does not match `{origTy.render}`"
    else do
      let exFvs <- freeVarNamesChecked 1024 thEx.concl
      if exFvs.contains v then
        .error s!"Thm.existsElim: eigenvariable `{v}` occurs free in existential theorem"
      else do
        let instP <- substTermChecked 1024 origV (.var v vty) body
        let remBodyHyps := removeHyp instP thBody.hyps
        let goalFvs <- freeVarNamesChecked 1024 thBody.concl
        let exHypFvs <- thEx.hyps.foldlM (fun acc h => do .ok (acc ++ (<- freeVarNamesChecked 1024 h))) []
        let remFvs <- remBodyHyps.foldlM (fun acc h => do .ok (acc ++ (<- freeVarNamesChecked 1024 h))) []
        if goalFvs.contains v || exHypFvs.contains v || remFvs.contains v then
          .error s!"Thm.existsElim: eigenvariable `{v}` escapes into goal or outer hypotheses"
        else do
          let hyps := unionHyps thEx.hyps remBodyHyps
          let _ <- checkConsistentVarTypes 1024 (thBody.concl :: hyps)
          .ok (Thm.mk hyps thBody.concl)
  | _ => .error s!"Thm.existsElim: expected existential theorem, got `{thEx.concl.render}`"

/-- Function extensionality: from `Γ ⊢ ∀ x : A. f x = g x` (with `x ∉ FV(f) ∪ FV(g)`),
    produce `Γ ⊢ f = g`. -/
def Thm.funExt (th : Thm) : Except String Thm :=
  match th.concl with
  | .forall v vty (.eq (.app f (.var v1 ty1)) (.app g (.var v2 ty2))) =>
    if v1 != v || v2 != v || ty1 != vty || ty2 != vty then
      .error "Thm.funExt: expected `forall (x : A). f x = g x`"
    else do
      let fFvs <- freeVarNamesChecked 1024 f
      let gFvs <- freeVarNamesChecked 1024 g
      if fFvs.contains v || gFvs.contains v then
        .error s!"Thm.funExt: bound variable `{v}` occurs free in function term"
      else do
        let fTy <- holTermWellTyped none f
        let gTy <- holTermWellTyped none g
        match fTy, gTy with
        | .arrow dom1 _, .arrow dom2 _ =>
          if dom1 != vty || dom2 != vty || fTy != gTy then
            .error "Thm.funExt: function types do not match"
          else do
            let eqT := HolTerm.eq f g
            let _ <- checkConsistentVarTypes 1024 (eqT :: th.hyps)
            .ok (Thm.mk th.hyps eqT)
        | _, _ => .error "Thm.funExt: expected arrow-typed function terms"
  | _ => .error s!"Thm.funExt: expected `forall x. f x = g x`, got `{th.concl.render}`"

/-- Propositional extensionality: from `Γ1 ⊢ P → Q` and `Γ2 ⊢ Q → P`, produce `Γ1 ∪ Γ2 ⊢ P = Q`. -/
def Thm.propExt (thFwd thBwd : Thm) : Except String Thm :=
  match thFwd.concl, thBwd.concl with
  | .imp p1 q1, .imp q2 p2 => do
    let eqP <- alphaEqChecked 1024 p1 p2
    let eqQ <- alphaEqChecked 1024 q1 q2
    if !eqP || !eqQ then
      .error "Thm.propExt: implication directions do not match"
    else do
      let eqT := HolTerm.eq p1 q1
      let _ <- holTermWellTyped none eqT
      let hyps := unionHyps thFwd.hyps thBwd.hyps
      let _ <- checkConsistentVarTypes 1024 (eqT :: hyps)
      .ok (Thm.mk hyps eqT)
  | _, _ => .error "Thm.propExt: expected two implication theorems `P -> Q` and `Q -> P`"

/-- Polymorphic type instantiation (`α := T`) across hypotheses and conclusion of a proved theorem. -/
def Thm.typeInst (tySubst : List (String × HolTy)) (th : Thm) : Except String Thm := do
  if hasDupNames (tySubst.map Prod.fst) then
    .error "Thm.typeInst: duplicate type variable in substitution"
  else do
    let concl' <- substTermTyChecked 1024 tySubst th.concl
    let hyps' <- th.hyps.mapM (substTermTyChecked 1024 tySubst)
    let cty <- holTermWellTyped none concl'
    if cty != .bool then .error "Thm.typeInst: instantiated conclusion is not Bool"
    else do
      for h in hyps' do
        let hty <- holTermWellTyped none h
        if hty != .bool then throw "Thm.typeInst: instantiated hypothesis is not Bool"
      let _ <- checkConsistentVarTypes 1024 (concl' :: hyps')
      .ok (Thm.mk hyps' concl')

/-- Strong / well-founded integer induction bounded below by `base`:
    given `outerHyps ∪ { base ≤ v, ∀ k : Int. (base ≤ k ∧ k < v) → P(k) } ⊢ P(v)`
    (with `v` fresh w.r.t. `base` and `outerHyps`), produce
    `outerHyps ⊢ ∀ v : Int. base ≤ v → P(v)`. -/
def Thm.intInduction (varName : String) (base : HolTerm) (goal : HolTerm)
    (outerHyps : List HolTerm) (thStep : Thm) : Except String Thm := do
  let baseTy <- holTermWellTyped none base
  if baseTy != .int then
    .error "Thm.intInduction: base bound must have type Int"
  else do
    let gTy <- holTermWellTyped none goal
    if gTy != .bool then
      .error "Thm.intInduction: goal must have type Bool"
    else do
      for oh in outerHyps do
        let ohTy <- holTermWellTyped none oh
        if ohTy != .bool then throw "Thm.intInduction: outer hypothesis must have type Bool"
      let goalFvTypes <- freeVarTypesChecked 1024 goal
      match goalFvTypes.find? (fun (k, _) => k == varName) with
      | some (_, vt) =>
        if vt != .int then
          throw s!"Thm.intInduction: induction variable `{varName}` has type `{vt.render}` in goal, expected `Int`"
      | none => pure ()
      let baseFvs <- freeVarNamesChecked 1024 base
      let outerFvs <- outerHyps.foldlM (fun acc h => do .ok (acc ++ (<- freeVarNamesChecked 1024 h))) []
      if baseFvs.contains varName || outerFvs.contains varName then
        .error s!"Thm.intInduction: induction variable `{varName}` occurs free in base or outer hypotheses"
      else do
        let eqG <- alphaEqChecked 1024 thStep.concl goal
        if !eqG then
          .error s!"Thm.intInduction: step theorem conclusion `{thStep.concl.render}` does not match `{goal.render}`"
        else do
          let gFvs := goalFvTypes.map Prod.fst
          let kName := freshAvoid "k" (varName :: baseFvs ++ outerFvs ++ gFvs)
          let goalK <- substTermChecked 1024 varName (.var kName .int) goal
          let hypGe := HolTerm.le base (.var varName .int)
          let strongIh :=
            HolTerm.forall kName .int
              (.imp (.and (.le base (.var kName .int)) (.lt (.var kName .int) (.var varName .int))) goalK)
          let allowedHyps := unionHyps outerHyps [hypGe, strongIh]
          let allAllowed <- thStep.hyps.foldlM (fun ok h =>
            if !ok then .ok false
            else allowedHyps.foldlM (fun found a =>
              if found then .ok true else alphaEqChecked 1024 h a) false) true
          if !allAllowed then
            .error "Thm.intInduction: step proof uses undischarged extra hypothesis"
          else do
            let concl := HolTerm.forall varName .int (.imp hypGe goal)
            let _ <- checkConsistentVarTypes 1024 (concl :: outerHyps)
            .ok (Thm.mk outerHyps concl)

/-- Direct ADT constructor distinctness: for distinct constructors `C1 ≠ C2` of the same
    registered ADT at identical type, produce `⊢ ~(C1 args1 = C2 args2)`. -/
def Thm.ctorDistinct (thy : HolTheory) (t1 t2 : HolTerm) : Except String Thm :=
  match t1, t2 with
  | .ctorApp adt1 c1 _ ty1, .ctorApp adt2 c2 _ ty2 =>
    if adt1 != adt2 || ty1 != ty2 then
      .error "Thm.ctorDistinct: constructors must belong to the same ADT type"
    else if c1 == c2 then
      .error s!"Thm.ctorDistinct: constructors `{c1}` and `{c2}` are identical"
    else
      match thy.findAdt adt1 with
      | none => .error s!"Thm.ctorDistinct: unknown ADT `{adt1}`"
      | some adtDef =>
        if hasDupNames (adtDef.ctors.map (·.name)) then
          .error s!"Thm.ctorDistinct: ADT `{adt1}` has duplicate constructor names"
        else do
          let _ <- holTermWellTyped (some thy) t1
          let _ <- holTermWellTyped (some thy) t2
          let concl := HolTerm.not (.eq t1 t2)
          let _ <- checkConsistentVarTypes 1024 [concl]
          .ok (Thm.mk [] concl)
  | _, _ => .error "Thm.ctorDistinct: expected two constructor applications"

/-- Direct ADT constructor injectivity: from `Γ ⊢ C a_0 .. a_{k-1} = C b_0 .. b_{k-1}` on a
    registered ADT (or `_Tuple`), produce `Γ ⊢ a_i = b_i`. -/
def Thm.ctorInjective (thy : HolTheory) (thEq : Thm) (fieldIdx : Nat) : Except String Thm :=
  match thEq.concl with
  | .eq (.ctorApp adt1 c1 args1 ty1) (.ctorApp adt2 c2 args2 ty2) =>
    if adt1 != adt2 || c1 != c2 || ty1 != ty2 || args1.length != args2.length then
      .error "Thm.ctorInjective: expected equality between identical ADT constructors"
    else
      match args1[fieldIdx]?, args2[fieldIdx]? with
      | some a, some b => do
        if adt1 != "_Tuple" then
          match thy.findAdt adt1 with
          | none => throw s!"Thm.ctorInjective: unknown ADT `{adt1}`"
          | some adtDef =>
            if hasDupNames (adtDef.ctors.map (·.name)) then
              throw s!"Thm.ctorInjective: ADT `{adt1}` has duplicate constructor names"
        let _ <- holTermWellTyped (some thy) thEq.concl
        let concl := HolTerm.eq a b
        let _ <- holTermWellTyped (some thy) concl
        let _ <- checkConsistentVarTypes 1024 (concl :: thEq.hyps)
        .ok (Thm.mk thEq.hyps concl)
      | _, _ => .error s!"Thm.ctorInjective: field index {fieldIdx} out of range"
  | _ => .error "Thm.ctorInjective: expected constructor equality theorem"

/-! UTF-8 sequence rules. `String.slice` denotes a half-open byte interval.
    No rule specifies a value at a bad offset (not even for an empty slice).
    See the corresponding interpreter lemmas in Proofs/Core/StringRanges. -/

def HolTerm.strAppend (a b : HolTerm) : HolTerm :=
  .app (.app (.const "String.append" (.arrow .string (.arrow .string .string))) a) b

def HolTerm.strBoundary (s i : HolTerm) : HolTerm :=
  .app (.app (.const "String.isBoundary" (.arrow .string (.arrow .int .bool))) s) i

def HolTerm.strPart (s i j : HolTerm) : HolTerm :=
  .app (.app (.app (.const "String.slice" (.arrow .string (.arrow .int (.arrow .int .string)))) s) i) j

def HolTerm.strTrySub (s i j : HolTerm) : HolTerm :=
  let ty := HolTy.adt "Maybe" [.string]
  .app (.app (.app (.const "StrSlice.trySub" (.arrow .string (.arrow .int (.arrow .int ty)))) s) i) j

def HolTerm.strChar (c : HolTerm) : HolTerm :=
  .app (.app (.const "String.pushChar" (.arrow .string (.arrow .char .string))) (.strLit "")) c

def HolTerm.strCharAt (s i : HolTerm) : HolTerm :=
  .app (.app (.const "StrSlice.charAt" (.arrow .string (.arrow .int (.adt "Maybe" [.char])))) s) i

private def rangeHyps (s i j : HolTerm) : List HolTerm :=
  [.le (.intLit 0) i, .le i j, .le j (.strLen s), .strBoundary s i, .strBoundary s j]

def Thm.strEmpty (s : HolTerm) (left : Bool) : Except String Thm := do
  let lhs := if left then HolTerm.strAppend (.strLit "") s else HolTerm.strAppend s (.strLit "")
  let _ <- holTermWellTyped none (.eq lhs s)
  return Thm.mk [] (.eq lhs s)

def Thm.strAssoc (a b c : HolTerm) : Except String Thm := do
  let eq := HolTerm.eq (.strAppend a (.strAppend b c)) (.strAppend (.strAppend a b) c)
  let _ <- holTermWellTyped none eq
  return Thm.mk [] eq

/-- An in-bounds byte read of a UTF-8 string literal. -/
def HolTerm.strByte (s i : HolTerm) : HolTerm :=
  .app (.app (.const "String.byteAt" (.arrow .string (.arrow .int .byte))) s) i

def HolTerm.byteLit (n : Nat) : HolTerm :=
  .app (.const "Byte.lit" (.arrow .int .byte)) (.intLit n)

def Thm.strLitLen (s : String) : Thm :=
  Thm.mk [] (.eq (.strLen (.strLit s)) (.intLit s.toByteArray.size))

def Thm.strLitByte (s : String) (i : Int) : Except String Thm := do
  if i < 0 then throw "negative byte index"
  let some b := s.toByteArray[i.toNat]? | throw "byte index out of bounds"
  return Thm.mk [] (.eq (.strByte (.strLit s) (.intLit i)) (.byteLit b.toNat))

/-- An ASCII byte cannot be part of a longer UTF-8 encoding. Do not use
    this rule for non-ASCII bytes or for unguarded byte reads. -/
def Thm.strAscii (s i : HolTerm) (n : Int) : Except String Thm := do
  unless 0 <= n && n < 128 do throw "not an ASCII byte"
  let hs := [HolTerm.le (.intLit 0) i, .lt i (.strLen s), .eq (.strByte s i) (.byteLit n.toNat)]
  let p := HolTerm.and (.strBoundary s i) (.strBoundary s (.add i (.intLit 1)))
  let _ <- holTermWellTyped none (hs.foldr HolTerm.imp p)
  return Thm.mk hs p

def Thm.strPartLen (s i j : HolTerm) : Except String Thm := do
  let eq := HolTerm.eq (.strLen (.strPart s i j)) (.sub j i)
  let _ <- holTermWellTyped none eq
  return Thm.mk (rangeHyps s i j) eq

def Thm.strPartByte (s i j k : HolTerm) : Except String Thm := do
  let eq := HolTerm.eq (.strByte (.strPart s i j) k) (.strByte s (.add i k))
  let _ <- holTermWellTyped none eq
  return Thm.mk (rangeHyps s i j ++ [.le (.intLit 0) k, .lt k (.sub j i)]) eq

def Thm.strEndpoint (s : HolTerm) (last : Bool) : Except String Thm := do
  let p := HolTerm.strBoundary s (if last then .strLen s else .intLit 0)
  let _ <- holTermWellTyped none p
  return Thm.mk [] p

def Thm.strFull (s : HolTerm) : Except String Thm := do
  let eq := HolTerm.eq (.strPart s (.intLit 0) (.strLen s)) s
  let _ <- holTermWellTyped none eq
  return Thm.mk [] eq

def Thm.strPoint (s i : HolTerm) : Except String Thm := do
  let eq := HolTerm.eq (.strPart s i i) (.strLit "")
  let _ <- holTermWellTyped none eq
  return Thm.mk (rangeHyps s i i) eq

def Thm.strAdjacent (s i j k : HolTerm) : Except String Thm := do
  let eq := HolTerm.eq (.strAppend (.strPart s i j) (.strPart s j k)) (.strPart s i k)
  let _ <- holTermWellTyped none eq
  return Thm.mk (rangeHyps s i j ++ rangeHyps s j k) eq

def Thm.strTrySub (thy : HolTheory) (s i j : HolTerm) : Except String Thm := do
  let ty := HolTy.adt "Maybe" [.string]
  let eq := HolTerm.eq (.strTrySub s i j) (.ctorApp "Maybe" "Just" [.strPart s i j] ty)
  let _ <- holTermWellTyped (some thy) eq
  return Thm.mk (rangeHyps s i j) eq

/-- A whole UTF-8 needle, *not* an arbitrary sequence of bytes. An empty
    match alone says nothing about whether its position is a boundary. -/
def Thm.strMatch (h s i k : HolTerm) : Except String Thm := do
  let vs <- checkConsistentVarTypes 1024 [h, s, i, k]
  let v := freshAvoid "j" (vs.map Prod.fst)
  let j := HolTerm.var v .int
  let agree := HolTerm.forall v .int (.imp (.and (.le (.intLit 0) j) (.lt j (.strLen s)))
    (.eq (.strByte h (.add i j)) (.strByte s j)))
  let cond := HolTerm.or (.lt (.intLit 0) (.strLen s)) (.or (.eq i (.intLit 0)) (.eq k (.strLen h)))
  let hit := HolTerm.and (.strBoundary h i) (.and (.strBoundary h k) (.eq (.strPart h i k) s))
  let hs := [HolTerm.le (.intLit 0) i, .eq k (.add i (.strLen s)), .le k (.strLen h), cond, agree]
  let _ <- holTermWellTyped none (hs.foldr HolTerm.imp hit)
  return Thm.mk hs hit

/-- Width of a Unicode scalar, in bytes. `Char.toInt` is its code point. -/
def Thm.strCharWidth (c : HolTerm) : Except String Thm := do
  let cp := HolTerm.app (.const "Char.toInt" (.arrow .char .int)) c
  let width := HolTerm.ite (.le cp (.intLit 127)) (.intLit 1)
    (.ite (.le cp (.intLit 2047)) (.intLit 2) (.ite (.le cp (.intLit 65535)) (.intLit 3) (.intLit 4)))
  let eq := HolTerm.eq width (.strLen (.strChar c))
  let _ <- holTermWellTyped none eq
  return Thm.mk [] eq

/-- A successful read of a character identifies its entire byte interval. -/
def Thm.strCharHit (thy : HolTheory) (s i c : HolTerm) : Except String Thm := do
  let test := HolTerm.eq (.strCharAt s i) (.ctorApp "Maybe" "Just" [c] (.adt "Maybe" [.char]))
  let k := HolTerm.add i (.strLen (.strChar c))
  let hit := HolTerm.and (.le (.intLit 0) i) (.and (.le k (.strLen s))
    (.and (.strBoundary s i) (.and (.strBoundary s k) (.eq (.strPart s i k) (.strChar c)))))
  let _ <- holTermWellTyped (some thy) (.imp test hit)
  return Thm.mk [test] hit

/-! ### Core `Array` Axioms (Exact Semantics Matching `Xylem/Core/Eval.lean`) -/

def HolTerm.arrGet (elemTy : HolTy) (arr idx : HolTerm) : HolTerm :=
  .app (.app (.const "Array.get" (.arrow (.array elemTy) (.arrow .int elemTy))) arr) idx

def HolTerm.arrSet (elemTy : HolTy) (arr idx val : HolTerm) : HolTerm :=
  .app (.app (.app (.const "Array.set" (.arrow (.array elemTy) (.arrow .int (.arrow elemTy (.array elemTy))))) arr) idx) val

def HolTerm.arrPush (elemTy : HolTy) (arr val : HolTerm) : HolTerm :=
  .app (.app (.const "Array.push" (.arrow (.array elemTy) (.arrow elemTy (.array elemTy)))) arr) val

def HolTerm.arrAppend (elemTy : HolTy) (xs ys : HolTerm) : HolTerm :=
  let aty := HolTy.array elemTy
  .app (.app (.const "Array.append" (.arrow aty (.arrow aty aty))) xs) ys

def HolTerm.arrReplicate (elemTy : HolTy) (n val : HolTerm) : HolTerm :=
  .app (.app (.const "Array.replicate" (.arrow .int (.arrow elemTy (.array elemTy)))) n) val

def HolTerm.arrSwap (elemTy : HolTy) (arr i j : HolTerm) : HolTerm :=
  .app (.app (.app (.const "Array.swap" (.arrow (.array elemTy) (.arrow .int (.arrow .int (.array elemTy))))) arr) i) j

/-- Length of a structural literal, including the polymorphic empty array. -/
def Thm.arrLenLiteral (elemTy : HolTy) (xs : List HolTerm) : Except String Thm := do
  let arr := HolTerm.ctorApp "_Array" "_Array" xs (.array elemTy)
  let concl := HolTerm.eq (.arrLen elemTy arr) (.intLit xs.length)
  let _ <- holTermWellTyped none concl
  return Thm.mk [] concl

/-- A concrete literal can only be read at a checked, in-range position. -/
def Thm.arrGetLiteral (elemTy : HolTy) (xs : List HolTerm) (i : Nat) : Except String Thm := do
  let some x := xs[i]? | throw "Thm.arrGetLiteral: index out of bounds"
  let arr := HolTerm.ctorApp "_Array" "_Array" xs (.array elemTy)
  let concl := HolTerm.eq (.arrGet elemTy arr (.intLit i)) x
  let _ <- holTermWellTyped none concl
  return Thm.mk [] concl

/-- Finite sequence extensionality. Demand BOTH equal lengths and pointwise
    agreement over the full common domain. Never reason about out-of-range reads. -/
def Thm.arrExt (elemTy : HolTy) (xs ys : HolTerm) : Except String Thm := do
  let vs <- checkConsistentVarTypes 1024 [xs, ys]
  let name := freshAvoid "j" (vs.map Prod.fst)
  let j := HolTerm.var name .int
  let len := HolTerm.arrLen elemTy ys
  let sameSize := HolTerm.eq (.arrLen elemTy xs) len
  let agree := HolTerm.forall name .int (.imp (.and (.le (.intLit 0) j) (.lt j len))
    (.eq (.arrGet elemTy xs j) (.arrGet elemTy ys j)))
  let _ <- holTermWellTyped none (.and sameSize agree)
  return Thm.mk [sameSize, agree] (.eq xs ys)

/-- On a nonempty array `pop` returns a shorter array and the last element.
    Introduce the prefix existentially; no new constant or arbitrary witness.
    Only reads strictly inside that prefix are preserved. -/
def Thm.arrPopNonempty (thy : HolTheory) (elemTy : HolTy) (xs : HolTerm) : Except String Thm := do
  let aty := HolTy.array elemTy
  let opt := HolTy.adt "Maybe" [elemTy]
  let pair := HolTy.tuple [aty, opt]
  let popped := HolTerm.app (.const "Array.pop" (.arrow aty pair)) xs
  let len := HolTerm.arrLen elemTy xs
  let idx := HolTerm.sub len (.intLit 1)
  let used <- freeVarNamesChecked 1024 xs
  let name := freshAvoid "rest" used
  let rest := HolTerm.var name aty
  let last := HolTerm.ctorApp "Maybe" "Just" [.arrGet elemTy xs idx] opt
  let result := HolTerm.ctorApp "_Tuple" "_Tuple" [rest, last] pair
  let j := freshAvoid "j" (name :: used)
  let i := HolTerm.var j .int
  let size := HolTerm.arrLen elemTy rest
  let reads := HolTerm.forall j .int (.imp (.and (.le (.intLit 0) i) (.lt i size))
    (.eq (.arrGet elemTy rest i) (.arrGet elemTy xs i)))
  let concl := HolTerm.exists name aty (.and (.eq size idx) (.and reads (.eq popped result)))
  let _ <- holTermWellTyped (some thy) concl
  return Thm.mk [.lt (.intLit 0) len] concl

/-- A push supplies the *specific* prefix and value returned by pop. Unlike
    a pop on an arbitrary array, this needs neither a premise nor a witness. -/
def Thm.arrPopPush (thy : HolTheory) (elemTy : HolTy) (xs x : HolTerm) : Except String Thm := do
  let aty := HolTy.array elemTy
  let opt := HolTy.adt "Maybe" [elemTy]
  let pair := HolTy.tuple [aty, opt]
  let popped := HolTerm.app (.const "Array.pop" (.arrow aty pair)) (.arrPush elemTy xs x)
  let result := HolTerm.ctorApp "_Tuple" "_Tuple" [xs, .ctorApp "Maybe" "Just" [x] opt] pair
  let concl := HolTerm.eq popped result
  let _ <- holTermWellTyped (some thy) concl
  return Thm.mk [] concl

/-- Length is additive under concatenation. -/
def Thm.arrLenAppend (elemTy : HolTy) (xs ys : HolTerm) : Except String Thm := do
  let concl := HolTerm.eq (.arrLen elemTy (.arrAppend elemTy xs ys))
    (.add (.arrLen elemTy xs) (.arrLen elemTy ys))
  let _ <- holTermWellTyped none concl
  return Thm.mk [] concl

/-- At the join the first element of the right array is at offset zero.
    Do not reduce past-end reads, even when one side is empty. -/
def Thm.arrGetAppend (elemTy : HolTy) (xs ys j : HolTerm) : Except String Thm := do
  let n := HolTerm.arrLen elemTy xs
  let concl := HolTerm.eq (.arrGet elemTy (.arrAppend elemTy xs ys) j)
    (.ite (.lt j n) (.arrGet elemTy xs j) (.arrGet elemTy ys (.sub j n)))
  let _ <- holTermWellTyped none concl
  return Thm.mk [.le (.intLit 0) j, .lt j (.add n (.arrLen elemTy ys))] concl

/-- `⊢ 0 ≤ Array.length arr`. -/
def Thm.arrLenNonneg (elemTy : HolTy) (arr : HolTerm) : Except String Thm := do
  let aty <- holTermWellTyped none arr
  if aty != .array elemTy then .error "Thm.arrLenNonneg: expected Array term"
  else
    let concl := HolTerm.le (.intLit 0) (.arrLen elemTy arr)
    let _ <- checkConsistentVarTypes 1024 [concl]
    .ok (Thm.mk [] concl)

/-- `[0 ≤ idx, idx < Array.length arr] ⊢ Array.length (Array.set arr idx val) = Array.length arr`. -/
def Thm.arrLenSet (elemTy : HolTy) (arr idx val : HolTerm) : Except String Thm := do
  let aty <- holTermWellTyped none arr
  let ity <- holTermWellTyped none idx
  let vty <- holTermWellTyped none val
  if aty != .array elemTy || ity != .int || vty != elemTy then
    .error "Thm.arrLenSet: type mismatch"
  else
    let lenA := HolTerm.arrLen elemTy arr
    let h1 := HolTerm.le (.intLit 0) idx
    let h2 := HolTerm.lt idx lenA
    let concl := HolTerm.eq (.arrLen elemTy (.arrSet elemTy arr idx val)) lenA
    let _ <- checkConsistentVarTypes 1024 [concl, h1, h2]
    .ok (Thm.mk [h1, h2] concl)

/-- `[0 ≤ idx, idx < len, 0 ≤ j, j < len] ⊢ Array.get (Array.set arr idx val) j = if j = idx then val else Array.get arr j`. -/
def Thm.arrGetSet (elemTy : HolTy) (arr idx val j : HolTerm) : Except String Thm := do
  let aty <- holTermWellTyped none arr
  let ity <- holTermWellTyped none idx
  let vty <- holTermWellTyped none val
  let jty <- holTermWellTyped none j
  if aty != .array elemTy || ity != .int || vty != elemTy || jty != .int then
    .error "Thm.arrGetSet: type mismatch"
  else
    let lenA := HolTerm.arrLen elemTy arr
    let hyps := [HolTerm.le (.intLit 0) idx, HolTerm.lt idx lenA, HolTerm.le (.intLit 0) j, HolTerm.lt j lenA]
    let concl := HolTerm.eq (.arrGet elemTy (.arrSet elemTy arr idx val) j)
                            (.ite (.eq j idx) val (.arrGet elemTy arr j))
    let _ <- checkConsistentVarTypes 1024 (concl :: hyps)
    .ok (Thm.mk hyps concl)

/-- `⊢ Array.length (Array.push arr val) = Array.length arr + 1`. -/
def Thm.arrLenPush (elemTy : HolTy) (arr val : HolTerm) : Except String Thm := do
  let aty <- holTermWellTyped none arr
  let vty <- holTermWellTyped none val
  if aty != .array elemTy || vty != elemTy then
    .error "Thm.arrLenPush: type mismatch"
  else
    let concl := HolTerm.eq (.arrLen elemTy (.arrPush elemTy arr val)) (.add (.arrLen elemTy arr) (.intLit 1))
    let _ <- checkConsistentVarTypes 1024 [concl]
    .ok (Thm.mk [] concl)

/-- `[0 ≤ j, j < Array.length arr + 1] ⊢ Array.get (Array.push arr val) j = if j = Array.length arr then val else Array.get arr j`. -/
def Thm.arrGetPush (elemTy : HolTy) (arr val j : HolTerm) : Except String Thm := do
  let aty <- holTermWellTyped none arr
  let vty <- holTermWellTyped none val
  let jty <- holTermWellTyped none j
  if aty != .array elemTy || vty != elemTy || jty != .int then
    .error "Thm.arrGetPush: type mismatch"
  else
    let lenA := HolTerm.arrLen elemTy arr
    let hyps := [HolTerm.le (.intLit 0) j, HolTerm.lt j (.add lenA (.intLit 1))]
    let concl := HolTerm.eq (.arrGet elemTy (.arrPush elemTy arr val) j)
                            (.ite (.eq j lenA) val (.arrGet elemTy arr j))
    let _ <- checkConsistentVarTypes 1024 (concl :: hyps)
    .ok (Thm.mk hyps concl)

/-- `[0 ≤ n] ⊢ Array.length (Array.replicate n val) = n`. -/
def Thm.arrLenReplicate (elemTy : HolTy) (n val : HolTerm) : Except String Thm := do
  let nty <- holTermWellTyped none n
  let vty <- holTermWellTyped none val
  if nty != .int || vty != elemTy then
    .error "Thm.arrLenReplicate: type mismatch"
  else
    let h1 := HolTerm.le (.intLit 0) n
    let concl := HolTerm.eq (.arrLen elemTy (.arrReplicate elemTy n val)) n
    let _ <- checkConsistentVarTypes 1024 [concl, h1]
    .ok (Thm.mk [h1] concl)

/-- `[0 ≤ n, 0 ≤ j, j < n] ⊢ Array.get (Array.replicate n val) j = val`. -/
def Thm.arrGetReplicate (elemTy : HolTy) (n val j : HolTerm) : Except String Thm := do
  let nty <- holTermWellTyped none n
  let vty <- holTermWellTyped none val
  let jty <- holTermWellTyped none j
  if nty != .int || vty != elemTy || jty != .int then
    .error "Thm.arrGetReplicate: type mismatch"
  else
    let hyps := [HolTerm.le (.intLit 0) n, HolTerm.le (.intLit 0) j, HolTerm.lt j n]
    let concl := HolTerm.eq (.arrGet elemTy (.arrReplicate elemTy n val) j) val
    let _ <- checkConsistentVarTypes 1024 (concl :: hyps)
    .ok (Thm.mk hyps concl)

/-- `[0 ≤ i, i < len, 0 ≤ j, j < len] ⊢ Array.length (Array.swap arr i j) = Array.length arr`. -/
def Thm.arrLenSwap (elemTy : HolTy) (arr i j : HolTerm) : Except String Thm := do
  let aty <- holTermWellTyped none arr
  let ity <- holTermWellTyped none i
  let jty <- holTermWellTyped none j
  if aty != .array elemTy || ity != .int || jty != .int then
    .error "Thm.arrLenSwap: type mismatch"
  else
    let lenA := HolTerm.arrLen elemTy arr
    let hyps := [HolTerm.le (.intLit 0) i, HolTerm.lt i lenA, HolTerm.le (.intLit 0) j, HolTerm.lt j lenA]
    let concl := HolTerm.eq (.arrLen elemTy (.arrSwap elemTy arr i j)) lenA
    let _ <- checkConsistentVarTypes 1024 (concl :: hyps)
    .ok (Thm.mk hyps concl)

/-- `[0 ≤ i, i < len, 0 ≤ j, j < len, 0 ≤ k, k < len] ⊢ Array.get (Array.swap arr i j) k = if k = i then Array.get arr j else if k = j then Array.get arr i else Array.get arr k`. -/
def Thm.arrGetSwap (elemTy : HolTy) (arr i j k : HolTerm) : Except String Thm := do
  let aty <- holTermWellTyped none arr
  let ity <- holTermWellTyped none i
  let jty <- holTermWellTyped none j
  let kty <- holTermWellTyped none k
  if aty != .array elemTy || ity != .int || jty != .int || kty != .int then
    .error "Thm.arrGetSwap: type mismatch"
  else
    let lenA := HolTerm.arrLen elemTy arr
    let hyps :=
      [ HolTerm.le (.intLit 0) i, HolTerm.lt i lenA
      , HolTerm.le (.intLit 0) j, HolTerm.lt j lenA
      , HolTerm.le (.intLit 0) k, HolTerm.lt k lenA ]
    let rhs :=
      HolTerm.ite (.eq k i) (.arrGet elemTy arr j)
        (.ite (.eq k j) (.arrGet elemTy arr i) (.arrGet elemTy arr k))
    let concl := HolTerm.eq (.arrGet elemTy (.arrSwap elemTy arr i j) k) rhs
    let _ <- checkConsistentVarTypes 1024 (concl :: hyps)
    .ok (Thm.mk hyps concl)

/-! ### Fixed-width integers -/

/-- `[lo ≤ n, n ≤ hi] ⊢ toInt (ofInt n) = n`. -/
def Thm.fixedToIntOfInt (ty : HolTy) (n : HolTerm) : Except String Thm := do
  match holFixedInt? ty with
  | none => .error "Thm.fixedToIntOfInt: not a fixed-width integer type"
  | some f =>
    if (<- holTermWellTyped none n) != .int then .error "Thm.fixedToIntOfInt: expected an Int term"
    else
      let hyps := [HolTerm.le (.intLit f.lo) n, HolTerm.le n (.intLit f.hi)]
      let concl := HolTerm.eq (.fixedToInt f ty (.fixedOfInt f ty n)) n
      let _ <- checkConsistentVarTypes 1024 (concl :: hyps)
      .ok (Thm.mk hyps concl)

/-- `⊢ ofInt (toInt x) = x`. -/
def Thm.fixedOfIntToInt (ty : HolTy) (x : HolTerm) : Except String Thm := do
  match holFixedInt? ty with
  | none => .error "Thm.fixedOfIntToInt: not a fixed-width integer type"
  | some f =>
    if (<- holTermWellTyped none x) != ty then .error "Thm.fixedOfIntToInt: type mismatch"
    else
      let concl := HolTerm.eq (.fixedOfInt f ty (.fixedToInt f ty x)) x
      let _ <- checkConsistentVarTypes 1024 [concl]
      .ok (Thm.mk [] concl)

/-! ### Fixed-width bit equalities

    This adapter, like the array rules, connects *typed* HOL builtins to
    their model. Keep it independent of any library function. Unknown
    words are independent inputs, identified by the checked structural
    key, never the display name. In particular, not every logical Int is
    an i64: require a proof of that at every opaque Int leaf. -/
private def wordType? : HolTy -> Option (String × Nat)
  | .byte => some ("Byte", 8)
  | .int => some ("Int", 64)
  | .adt "UInt32" [] => some ("UInt32", 32)
  | .adt "Int32" [] => some ("Int32", 32)
  | .adt "UInt64" [] => some ("UInt64", 64)
  | _ => none

private def wordCast? (name : String) (src dst : HolTy) : Bool :=
  match name, src, dst with
  | "Byte.toInt", .byte, .int
  | "UInt32.toInt", .adt "UInt32" [], .int
  | "UInt64.wrappingToInt", .adt "UInt64" [], .int
  | "Byte.wrappingFromInt", .int, .byte
  | "Int32.wrappingFromInt", .int, .adt "Int32" []
  | "UInt32.wrappingFromInt", .int, .adt "UInt32" []
  | "UInt64.wrappingFromInt", .int, .adt "UInt64" []
  | "Int32.fromUInt32", .adt "UInt32" [], .adt "Int32" []
  | "UInt32.fromInt32", .adt "Int32" [], .adt "UInt32" [] => true
  -- Not e.g. Int32.toInt: widening a signed value needs sign extension.
  | _, _, _ => false

private def wordExpr : Nat -> HolTy -> HolTerm -> Except String (BitWires.Expr × List HolTerm)
  | 0, _, _ => .error "bit equality: depth exceeded"
  | fuel+1, ty, t => do
    let some (family, width) := wordType? ty | throw "bit equality: not an integer"
    let atom : Except String (BitWires.Expr × List HolTerm) := do
      let key <- holTermKeyChecked 1024 t
      return (.low width (.input key), if ty == .int then [.inI64 t] else [])
    match t with
    | .intLit n =>
      unless i64Min <= n && n <= i64Max do throw "bit equality: Int literal out of range"
      return (.lit (Int64.ofInt n).toUInt64.toNat, [])
    | .app (.const op (.arrow src dst)) x =>
      if let .intLit n := x then
        let literal := match holFixedInt? ty with
          | some f => op == f.ofInt && f.lo <= n && n <= f.hi
          | none => false
        if literal && src == .int then return (.lit (n % (2 ^ width : Int)).toNat, [])
      unless wordCast? op src dst do return <- atom
      let (arg, hs) <- wordExpr fuel src x
      return (.low width arg, hs)
    | .app (.app (.const op (.arrow a (.arrow b _))) x) y =>
      if a == ty && b == .int && (op == family ++ ".shl" || op == family ++ ".lshr") then
        let .intLit k := y | throw "bit equality: nonliteral shift"
        unless 0 <= k && k.toNat < width do throw "bit equality: shift out of range"
        let (arg, hs) <- wordExpr fuel ty x
        if op == family ++ ".shl" then return (.low width (.shl k.toNat arg), hs)
        return (.shr k.toNat arg, hs)
      if a == ty && b == ty && (op == family ++ ".bitAnd" || op == family ++ ".bitOr") then
        let (l, hs) <- wordExpr fuel ty x
        let (r, ks) <- wordExpr fuel ty y
        return (if op == family ++ ".bitAnd" then .band l r else .bor l r, hs ++ ks)
      atom
    | _ => atom

/-- Compare *all* bits, not just those selected by either mask. Only the
    fixed-width types have an injective encoding without range hypotheses. -/
def Thm.bitEq (x y : HolTerm) : Except String Thm := do
  let ty <- holTermWellTyped none x
  let some (_, width) := wordType? ty | throw "bit equality: not a word"
  unless (<- holTermWellTyped none y) == ty do throw "bit equality: type mismatch"
  let (a, hs) <- wordExpr 128 ty x
  let (b, ks) <- wordExpr 128 ty y
  unless BitWires.agree width a b do throw "bit equality: bits differ"
  let eq := HolTerm.eq x y
  let conds := (hs ++ ks).eraseDupsBy (alphaEq 1024)
  let _ <- checkConsistentVarTypes 1024 (eq :: conds)
  return Thm.mk conds eq

/-!
### Sound Linear-Integer, Interval, Disequality, Equality, & Finite-Float Decision Rule (`Thm.arithDecide`)
-/

structure HolLin where
  const : Int
  terms : List (String × Int) -- keyed by injective `holTermKeyChecked` of atomic int subterms
  deriving Repr, BEq

def holLinAddCoeff (k : String) (c : Int) : List (String × Int) -> List (String × Int)
  | [] => if c == 0 then [] else [(k, c)]
  | (n, cur) :: rest =>
    if n == k then
      let nc := cur + c
      if nc == 0 then rest else (k, nc) :: rest
    else (n, cur) :: holLinAddCoeff k c rest

def holLinAdd (a b : HolLin) : HolLin :=
  { const := a.const + b.const
  , terms := b.terms.foldl (fun acc (k, c) => holLinAddCoeff k c acc) a.terms }

def holLinNeg (a : HolLin) : HolLin :=
  { const := -a.const, terms := a.terms.map (fun (k, c) => (k, -c)) }

def holLinSub (a b : HolLin) : HolLin :=
  holLinAdd a (holLinNeg b)

def holLinScale (k : Int) (a : HolLin) : HolLin :=
  if k == 0 then { const := 0, terms := [] }
  else { const := k * a.const, terms := a.terms.map (fun (n, c) => (n, k * c)) }

def holLinIsConst (a : HolLin) : Option Int :=
  if a.terms.isEmpty then some a.const else none

/-- Fail-closed conversion of a `HolTerm` of type `Int` into a normalized `HolLin`,
    keying every opaque int subterm by injective `holTermKeyChecked` (zero `render` collisions!). -/
def termToHolLinChecked (fuel : Nat) (t : HolTerm) : Except String HolLin :=
  match fuel with
  | 0 => .error "HOL kernel: linear arithmetic term depth exceeded"
  | fuel' + 1 =>
    match t with
    | .intLit n => .ok { const := n, terms := [] }
    | .neg a => do .ok (holLinNeg (<- termToHolLinChecked fuel' a))
    | .add a b => do .ok (holLinAdd (<- termToHolLinChecked fuel' a) (<- termToHolLinChecked fuel' b))
    | .sub a b => do .ok (holLinSub (<- termToHolLinChecked fuel' a) (<- termToHolLinChecked fuel' b))
    | .mul a b => do
      let la <- termToHolLinChecked fuel' a
      let lb <- termToHolLinChecked fuel' b
      match holLinIsConst la, holLinIsConst lb with
      | some ca, some cb => .ok { const := ca * cb, terms := [] }
      | some ca, none => .ok (holLinScale ca lb)
      | none, some cb => .ok (holLinScale cb la)
      | none, none => do .ok { const := 0, terms := [(<- holTermKeyChecked 1024 t, 1)] }
    | .ediv a b => do
      let la <- termToHolLinChecked fuel' a
      let lb <- termToHolLinChecked fuel' b
      match holLinIsConst la, holLinIsConst lb with
      | some ca, some cb =>
        if cb != 0 then .ok { const := ca / cb, terms := [] }
        else do .ok { const := 0, terms := [(<- holTermKeyChecked 1024 t, 1)] }
      | _, _ => do .ok { const := 0, terms := [(<- holTermKeyChecked 1024 t, 1)] }
    | .emod a b => do
      let la <- termToHolLinChecked fuel' a
      let lb <- termToHolLinChecked fuel' b
      match holLinIsConst la, holLinIsConst lb with
      | some ca, some cb =>
        if cb != 0 then .ok { const := ca % cb, terms := [] }
        else do .ok { const := 0, terms := [(<- holTermKeyChecked 1024 t, 1)] }
      | _, _ => do .ok { const := 0, terms := [(<- holTermKeyChecked 1024 t, 1)] }
    | other => do .ok { const := 0, terms := [(<- holTermKeyChecked 1024 other, 1)] }

/-- Collect the bounds of lengths and fixed-width integers (`holAtomBounds?`), keyed by the injective
    `holTermKeyChecked`. -/
def collectNonNegAtomsChecked (fuel : Nat) (t : HolTerm) : Except String (List HolLin) :=
  match fuel with
  | 0 => .error "HOL kernel: non-neg atom scan depth exceeded"
  | fuel' + 1 =>
    match t with
    | .app (.const fn headTy) arg => do
      let here <-
        match holAtomBounds? fn headTy with
        | some (lo, hi?) => do
          let k <- holTermKeyChecked 1024 t
          let atLeast : HolLin := { const := lo, terms := [(k, -1)] }
          match hi? with
          | some hi => .ok [atLeast, { const := -hi, terms := [(k, 1)] }]
          | none => .ok [atLeast]
        | none => .ok []
      let sub <- collectNonNegAtomsChecked fuel' arg
      .ok (here ++ sub)
    | .app f a | .eq f a | .and f a | .or f a | .imp f a
    | .add f a | .sub f a | .mul f a | .ediv f a | .emod f a | .lt f a | .le f a => do
      .ok ((<- collectNonNegAtomsChecked fuel' f) ++ (<- collectNonNegAtomsChecked fuel' a))
    | .not a | .neg a => collectNonNegAtomsChecked fuel' a
    | .ite c t1 t2 => do
      .ok ((<- collectNonNegAtomsChecked fuel' c)
           ++ (<- collectNonNegAtomsChecked fuel' t1)
           ++ (<- collectNonNegAtomsChecked fuel' t2))
    | .ctorApp _ _ args _ =>
      args.foldlM (fun acc a => do .ok (acc ++ (<- collectNonNegAtomsChecked fuel' a))) []
    | _ => .ok []

/-- Collect non-linear multiplication terms `a * b` so bounded intervals on `a` and `b`
    soundly bound `a * b`. -/
def collectMulTerms (fuel : Nat) (t : HolTerm) : List (HolTerm × HolTerm × HolTerm) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match t with
    | .mul a b =>
      (t, a, b) :: collectMulTerms fuel' a ++ collectMulTerms fuel' b
    | .app f a | .eq f a | .and f a | .or f a | .imp f a
    | .add f a | .sub f a | .ediv f a | .emod f a | .lt f a | .le f a =>
      collectMulTerms fuel' f ++ collectMulTerms fuel' a
    | .not a | .neg a => collectMulTerms fuel' a
    | .ite c t1 t2 =>
      collectMulTerms fuel' c ++ collectMulTerms fuel' t1 ++ collectMulTerms fuel' t2
    | _ => []

/-- Collect Euclidean division/modulo terms `a / b` and `a % b` so interval bounds on `a` and `b`
    soundly bound `a / b` and `a % b` whenever `b ≥ 1`. -/
def collectDivModTerms (fuel : Nat) (t : HolTerm) : List (HolTerm × Bool × HolTerm × HolTerm) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match t with
    | .ediv a b =>
      (t, false, a, b) :: collectDivModTerms fuel' a ++ collectDivModTerms fuel' b
    | .emod a b =>
      (t, true, a, b) :: collectDivModTerms fuel' a ++ collectDivModTerms fuel' b
    | .app f a | .eq f a | .and f a | .or f a | .imp f a
    | .add f a | .sub f a | .mul f a | .lt f a | .le f a =>
      collectDivModTerms fuel' f ++ collectDivModTerms fuel' a
    | .not a | .neg a => collectDivModTerms fuel' a
    | .ite c t1 t2 =>
      collectDivModTerms fuel' c ++ collectDivModTerms fuel' t1 ++ collectDivModTerms fuel' t2
    | _ => []

structure ArithFacts where
  leZeros : List HolLin
  neqZeros : List HolLin
  posAtoms : List HolTerm
  negAtoms : List HolTerm
  eqPairs : List (HolTerm × HolTerm)
  neqPairs : List (HolTerm × HolTerm)
  contradiction : Bool := false

def ArithFacts.empty : ArithFacts :=
  { leZeros := [], neqZeros := [], posAtoms := [], negAtoms := [], eqPairs := [], neqPairs := [] }

def addLeZero (e : HolLin) (f : ArithFacts) : ArithFacts :=
  match holLinIsConst e with
  | some c => if c > 0 then { f with contradiction := true } else f
  | none =>
    if f.leZeros.contains e then f else { f with leZeros := e :: f.leZeros }

def addNeqZero (e : HolLin) (f : ArithFacts) : ArithFacts :=
  match holLinIsConst e with
  | some c => if c == 0 then { f with contradiction := true } else f
  | none =>
    if f.neqZeros.contains e then f else { f with neqZeros := e :: f.neqZeros }

/-- Find the first binder-free `.ite c t1 t2` inside an atomic formula `t`. -/
def splitIteInTerm? (fuel : Nat) (t : HolTerm) : Option (HolTerm × HolTerm × HolTerm) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let split2 (a b : HolTerm) (mk : HolTerm -> HolTerm -> HolTerm) :
        Option (HolTerm × HolTerm × HolTerm) :=
      match splitIteInTerm? fuel' a with
      | some (c, a1, a2) => some (c, mk a1 b, mk a2 b)
      | none =>
        match splitIteInTerm? fuel' b with
        | some (c, b1, b2) => some (c, mk a b1, mk a b2)
        | none => none
    match t with
    | .ite c t1 t2 => some (c, t1, t2)
    | .not a => (splitIteInTerm? fuel' a).map fun (c, a1, a2) => (c, .not a1, .not a2)
    | .neg a => (splitIteInTerm? fuel' a).map fun (c, a1, a2) => (c, .neg a1, .neg a2)
    | .eq a b => split2 a b HolTerm.eq
    | .lt a b => split2 a b HolTerm.lt
    | .le a b => split2 a b HolTerm.le
    | .add a b => split2 a b HolTerm.add
    | .sub a b => split2 a b HolTerm.sub
    | .mul a b => split2 a b HolTerm.mul
    | .ediv a b => split2 a b HolTerm.ediv
    | .emod a b => split2 a b HolTerm.emod
    | .app f a => split2 f a HolTerm.app
    | _ => none

/-- Sound integer disequality tightening: `e <= 0 /\ (e != 0 \/ -e != 0) ==> e + 1 <= 0`. -/
def tightenHolLin (les : List HolLin) (neqs : List HolLin) : List HolLin :=
  les.foldl (fun acc e =>
    let hitsNeq := neqs.any (fun d => d == e || d == holLinNeg e)
    if hitsNeq then
      let tight := holLinAdd e { const := 1, terms := [] }
      if acc.contains tight then acc else tight :: acc
    else acc) les

/-- True iff `les` contains an explicit constant contradiction `c <= 0` with `c > 0`. -/
def hasConstClash (les : List HolLin) : Bool :=
  les.any fun e =>
    match holLinIsConst e with
    | some c => c > 0
    | none => false

/-- Extract sound single-variable integer interval bounds `[lo, hi]` for `key` from `les`. -/
def getHolLinBounds (les : List HolLin) (key : String) : Option Int × Option Int :=
  les.foldl (fun (lo?, hi?) e =>
    match e.terms with
    | [(k, c)] =>
      if k != key then (lo?, hi?)
      else if c > 0 then
        let u := (-e.const) / c
        let hi' := match hi? with | some h => some (min h u) | none => some u
        (lo?, hi')
      else if c < 0 then
        let d := -c
        let l := (e.const + d - 1) / d
        let lo' := match lo? with | some lo => some (max lo l) | none => some l
        (lo', hi?)
      else (lo?, hi?)
    | _ => (lo?, hi?)) (none, none)

/-- Propagate known intervals through an affine dividend. A missing lower
    bound need not prevent finding an upper bound (or conversely). -/
def affineBounds (les : List HolLin) (offset : Int) : List (String × Int) → Option Int × Option Int
  | [] => (some offset, some offset)
  | (k,c) :: rest =>
    let (lo, hi) := affineBounds les offset rest
    if c == 0 then (lo, hi) else
      let (a, b) := getHolLinBounds les k
      let (x, y) := if c > 0 then (a, b) else (b, a)
      (lo.bind fun l => x.map (fun v => c * v + l),
       hi.bind fun h => y.map (fun v => c * v + h))

def getLinBounds (les : List HolLin) (l : HolLin) : Option Int × Option Int :=
  affineBounds les l.const l.terms

/-- Intervals alone can lose the ordering of two inputs. An inequality
    `e ≤ 0` with `b + e = c` also gives the lower bound `c ≤ b`; e.g.
    `lo < hi` proves positivity of a range size `hi - lo + 1`. -/
def relationalLower (b : HolLin) : List HolLin → Option Int → Option Int
  | [], lo => lo
  | e :: es, lo =>
    match holLinIsConst (holLinAdd b e) with
    | none => relationalLower b es lo
    | some c => relationalLower b es (some (max c (lo.getD c)))

def divisorBounds (les : List HolLin) (b : HolLin) : Option Int × Option Int :=
  let (lo, hi) := getLinBounds les b
  if b.terms.length < 2 then (lo, hi) else (relationalLower b les lo, hi)

/-- `collectDivModTerms` visits parents first. Process children first and
    only once, so shared subexpressions don't exhaust the elimination cap. -/
def innerFirstUnique {α : Type} (same : α → α → Bool) (xs : List α) : List α :=
  (xs.foldr (fun x seen => if seen.any (same x) then seen else x :: seen) []).reverse

/-- An input inequality may already be impossible over the inferred box.
    Check it before bounded Fourier–Motzkin starts dropping combinations. -/
def intervalClash (bounds tests : List HolLin) : Bool :=
  tests.any fun e =>
    match (getLinBounds bounds e).1 with
    | some lo => lo > 0
    | none => false

/-- One step of sound Fourier–Motzkin elimination on variable `v` over `les` (bounded output cap). -/
def fmElimVar (v : String) (les : List HolLin) : List HolLin :=
  let pos := les.filter (fun e => match e.terms.find? (·.1 == v) with | some (_, c) => c > 0 | none => false)
  let neg := les.filter (fun e => match e.terms.find? (·.1 == v) with | some (_, c) => c < 0 | none => false)
  let rest := les.filter (fun e => !(e.terms.any (·.1 == v)))
  pos.foldl (fun acc ep =>
    match ep.terms.find? (·.1 == v) with
    | some (_, cp) =>
      neg.foldl (fun acc2 en =>
        if acc2.length >= 64 then acc2
        else
          match en.terms.find? (·.1 == v) with
          | some (_, cn) =>
            if cp > 0 && cn < 0 then
              let comb := holLinAdd (holLinScale (-cn) ep) (holLinScale cp en)
              if acc2.contains comb then acc2 else comb :: acc2
            else acc2
          | none => acc2) acc
    | none => acc) rest

/-- Iterative Fourier–Motzkin + disequality-tightening refutation loop. -/
def fmLoop (neqs : List HolLin) : List String -> List HolLin -> Bool
  | [], cur => hasConstClash cur
  | v :: vrest, cur =>
    if hasConstClash cur then true
    else
      let tightenedCur := tightenHolLin cur neqs
      if hasConstClash tightenedCur then true
      else fmLoop neqs vrest (fmElimVar v tightenedCur)

/-- Check whether `arg` is provably within `i64` range (hence `Float.fromInt arg` is finite). -/
def argProvablyInI64 (les : List HolLin) (arg : HolTerm) : Bool :=
  match termToHolLinChecked 64 arg with
  | .error _ => false
  | .ok la =>
    match holLinIsConst la with
    | some c => inI64Range c
    | none =>
      match la.terms with
      | [(k, 1)] =>
        if la.const == 0 then
          match getHolLinBounds les k with
          | (some lo, some hi) => i64Min <= lo && hi <= i64Max
          | _ => false
        else false
      | _ => false

/-- For a known positive divisor d and q = a / d, retain the relationship
    between q and a even when the dividend has no fixed upper bound:
    d*q ≤ a ≤ d*q + d - 1. This is Euclidean, not truncating division. -/
def addQuotientBounds (a : HolLin) (q : String) (d : Int) (hi : Option Int)
    (les : List HolLin) : List HolLin :=
  if hi == some d then
    holLinSub { const := 0, terms := [(q, d)] } a ::
    holLinAdd { const := 1 - d, terms := [(q, -d)] } a :: les
  else les

/-- A fixed positive divisor also relates the *remainder* to the quotient.
    Retain both directions of `a = q*d + r` as linear inequalities. -/
def addRemainderEq (a b : HolTerm) (la : HolLin) (r : String) (d : Int)
    (hi : Option Int) (les : List HolLin) : List HolLin :=
  if hi == some d then
    match holTermKeyChecked 1024 (.ediv a b) with
    | .ok q =>
      let diff := holLinSub la { const := 0, terms := [(q, d), (r, 1)] }
      diff :: holLinNeg diff :: les
    | .error _ => les
  else les

/-- The overflow guard `x <= limit / d` implies `x*d <= limit` when
    `d > 0`. Rebuild the exact quotient key, including its divisor. The
    list of possible dividends is only a search hint, not an assumption. -/
def addGuardedProduct (x d : HolTerm) (limits : List HolTerm) (les : List HolLin) : List HolLin :=
  match termToHolLinChecked 64 x, termToHolLinChecked 64 d, holTermKeyChecked 1024 (.mul x d) with
  | .ok ⟨0, [(kx, 1)]⟩, .ok ⟨0, [(kd, 1)]⟩, .ok k =>
    match (getHolLinBounds les kd).1 with
    | some lo =>
      if lo < 1 then les else
      let upper := limits.filterMap fun lim =>
        match holTermKeyChecked 1024 (.ediv lim d), termToHolLinChecked 64 lim with
        | .ok q, .ok ll =>
          if les.any (fun e => e.const == 0 && e.terms == [(kx,1),(q,-1)]) then
            some (holLinSub { const := 0, terms := [(k,1)] } ll)
          else none
        | _, _ => none
      match (getHolLinBounds les kx).1 with
      | some n => if n ≥ 0 then { const := 0, terms := [(k,-1)] } :: upper ++ les else upper ++ les
      | none => upper ++ les
    | none => les
  | _, _, _ => les

def guardedProducts (ms : List (HolTerm × HolTerm × HolTerm))
    (ds : List (HolTerm × Bool × HolTerm × HolTerm)) (les : List HolLin) : List HolLin :=
  if ds.isEmpty then les else
    let limits := innerFirstUnique (alphaEq 128) (ds.map (·.2.2.1))
    (innerFirstUnique (fun a b => alphaEq 128 a.1 b.1) ms).foldl
      (fun acc (_, x, d) => addGuardedProduct x d limits acc) les

/-- Base cases for finite arithmetic. An arbitrary HOL Int need not fit in an i64. -/
def basicFinite (les : List HolLin) (pos : List HolTerm) (t : HolTerm) : Bool :=
  match t with
  | .app (.const "Float.isFinite" (.arrow .float .bool)) arg =>
    match arg with
    | .floatLit _ fv => !(fv.isNaN || fv.isInf)
    | .app (.const "Float.fromInt" (.arrow .int .float)) iArg => argProvablyInI64 les iArg
    | .app (.const "Float.neg" (.arrow .float .float)) inner
    | .app (.const "Float.abs" (.arrow .float .float)) inner =>
      pos.any (fun p => alphaEq 1024 p (.isFinite inner))
    | .app (.const "Float.sqrt" (.arrow .float .float)) inner =>
      pos.any (fun p => alphaEq 1024 p (.isFinite inner)) &&
      pos.any (fun p =>
        alphaEq 1024 p (.floatLe (.floatLit "0.0" 0.0) inner)
        || alphaEq 1024 p (.floatLt (.floatLit "0.0" 0.0) inner))
    | .app (.const "Float32.toFloat" (.arrow (.adt "Float32" []) .float)) inner =>
      pos.any (fun p => alphaEq 1024 p (.isFinite32 inner))
    | _ => false
  | .app (.const "Float32.isFinite" (.arrow (.adt "Float32" []) .bool)) arg =>
    match arg with
    | .app (.const "Float32.lit" (.arrow .float (.adt "Float32" []))) (.floatLit _ fv) =>
      !(fv.toFloat32.isNaN || fv.toFloat32.isInf)
    | .app (.const "Float32.fromInt" (.arrow .int (.adt "Float32" []))) iArg => argProvablyInI64 les iArg
    | .app (.const "Float32.neg" (.arrow (.adt "Float32" []) (.adt "Float32" []))) inner
    | .app (.const "Float32.abs" (.arrow (.adt "Float32" []) (.adt "Float32" []))) inner =>
      pos.any (fun p => alphaEq 1024 p (.isFinite32 inner))
    | .app (.const "Float32.sqrt" (.arrow (.adt "Float32" []) (.adt "Float32" []))) inner =>
      pos.any (fun p => alphaEq 1024 p (.isFinite32 inner)) &&
      pos.any (fun p =>
        alphaEq 1024 p (.float32Le (.float32Lit "0.0" 0.0) inner)
        || alphaEq 1024 p (.float32Lt (.float32Lit "0.0" 0.0) inner))
    | _ => false
  | _ => false

/-- Order *only*, separately at each precision. Finite IEEE numbers have
    integer ranks (equal zeros have the same rank). These variables never
    enter integer arithmetic on program values, nor is `rank (a+b)` taken
    to mean `rank a + rank b`. -/
structure FloatOrder where
  finite : HolTerm → HolTerm
  lt : HolTerm → HolTerm → HolTerm
  le : HolTerm → HolTerm → HolTerm

def order64 : FloatOrder := ⟨.isFinite, .floatLt, .floatLe⟩
def order32 : FloatOrder := ⟨.isFinite32, .float32Lt, .float32Le⟩

/-- The signed value of an IEEE literal in units of its least subnormal.
    Decode only *after* rounding to the format used by the operation. A
    non-finite encoding has no bound. Both zeros denote the integer 0. -/
def ieeeUnits? (bits fractionBits exponentBits : Nat) : Option Int :=
  let hidden := 2 ^ fractionBits
  let sign := 2 ^ exponentBits
  let e := bits / hidden % sign
  let mantissa := bits % hidden
  if e + 1 == sign then none else
    let n := if e == 0 then mantissa else (hidden + mantissa) * 2 ^ (e - 1)
    some (if bits / hidden ≥ sign then -(Int.ofNat n) else Int.ofNat n)

/-- Format-specific syntax and bounds. The units are *not* the ranks of
    `FloatOrder`: arithmetic below bounds magnitudes, not representations
    of expressions in the linear solver. -/
structure FloatBounds extends FloatOrder where
  zero : HolTerm
  one : Nat
  largest : Nat
  literal : HolTerm → Option Int
  add : HolTerm → HolTerm → HolTerm
  sub : HolTerm → HolTerm → HolTerm
  mul : HolTerm → HolTerm → HolTerm
  div : HolTerm → HolTerm → HolTerm
  unary : String → HolTerm → HolTerm

def bounds64 : FloatBounds :=
  { order64 with
    zero := .floatLit "0.0" 0.0
    one := 2^1074, largest := (2^53 - 1) * 2^2045
    literal := fun t => match t with
      | .floatLit _ x => ieeeUnits? x.toBits.toNat 52 11
      | _ => none
    add := .floatAdd, sub := .floatSub, mul := .floatMul, div := .floatDiv
    unary := fun op x => .app (.const ("Float." ++ op) (.arrow .float .float)) x }

def bounds32 : FloatBounds :=
  { order32 with
    zero := .float32Lit "0.0" 0.0
    one := 2^149, largest := (2^24 - 1) * 2^253
    literal := fun t => match t with
      | .app (.const "Float32.lit" (.arrow .float (.adt "Float32" []))) (.floatLit _ x) =>
        ieeeUnits? x.toFloat32.toBits.toNat 23 8
      | _ => none
    add := .float32Bin "add", sub := .float32Bin "sub", mul := .float32Bin "mul", div := .float32Bin "div"
    unary := .float32Un }

namespace FloatBounds

/-- A negative literal in a program may still have an explicit negation. -/
def constant (f : FloatBounds) (x : HolTerm) : Option Int :=
  match x with
  | .app _ arg =>
    if alphaEq 1024 x (f.unary "neg" arg) then (f.literal arg).map Neg.neg else f.literal x
  | _ => f.literal x

def distinct (f : FloatBounds) (a b : HolTerm) : Bool :=
  match f.constant a, f.constant b with
  | some x, some y => x != y
  | _, _ => false

/-- Find a literal on one side of a comparison with a finite `x`. Negated
    comparisons are usable only because BOTH sides are known finite. -/
def endpoint (f : FloatBounds) (x : HolTerm) (lower affirm : Bool) (p : HolTerm) : Option Nat :=
  match p with
  | .app (.app _ a) b =>
    let left := lower == affirm
    let y := if left then a else b
    let l := if left then y else x
    let r := if left then x else y
    if alphaEq 1024 p (f.le l r) || alphaEq 1024 p (f.lt l r) then (f.constant y).map Int.natAbs else none
  | _ => none

/-- Use the tightest available bound on each side, independent of premise
    order. An upper bound on `abs x` supplies both sides at once. -/
def side (f : FloatBounds) (pos neg : List HolTerm) (x : HolTerm) (lower : Bool) : Nat :=
  let take := fun affirm best p => min best ((f.endpoint x lower affirm p).getD f.largest)
  neg.foldl (take false) (pos.foldl (take true) f.largest)

def limit (f : FloatBounds) (pos neg : List HolTerm) (x : HolTerm) : Nat :=
  min (max (f.side pos neg x true) (f.side pos neg x false)) (f.side pos neg (f.unary "abs" x) false)

/-- Check the *exact* magnitude bound before rounding. If it fits, rounding
    to nearest errs by at most that magnitude (zero is representable).
    The next operation thus gets a conservative bound even on subnormals. -/
def rounded (f : FloatBounds) (num den : Nat) : Option Nat :=
  if 0 < den ∧ num ≤ f.largest * den then some (min f.largest (2 * num / den)) else none

/-- A *positive* literal floor on a divisor. A negated comparison is
    usable only after the divisor itself has been proved finite. -/
def floorAt (f : FloatBounds) (x : HolTerm) (affirm : Bool) (p : HolTerm) : Nat :=
  match p with
  | .app (.app _ a) b =>
    let c := if affirm then a else b
    let l := if affirm then c else x
    let r := if affirm then x else c
    if alphaEq 1024 p (f.le l r) || alphaEq 1024 p (f.lt l r) then
      ((f.constant c).getD 0).toNat
    else 0
  | _ => 0

def divisor (f : FloatBounds) (pos neg : List HolTerm) (x : HolTerm) : Nat :=
  match f.constant x with
  | some i => i.natAbs
  | none =>
    let best := fun affirm b p => max b (f.floorAt x affirm p)
    neg.foldl (best false) (pos.foldl (best true) 0)

/-- Bound the actual rounded tree of squares and sums, not the exact
    dot product. The input callback must establish finite leaf bounds. -/
def squares (f : FloatBounds) (leaf : HolTerm → Option Nat) : Nat → HolTerm → Option Nat
  | n+1, t@(.app (.app _ a) b) =>
    if alphaEq 1024 t (f.mul a a) then do
      let u ← leaf a
      f.rounded (u * u) f.one
    else if alphaEq 1024 t (f.add a b) then do
      let u ← f.squares leaf n a
      let v ← f.squares leaf n b
      f.rounded (u + v) 1
    else none
  | _, _ => none

def binary (f : FloatBounds) (pos neg : List HolTerm) (t a b : HolTerm) (u v : Nat) : Option Nat :=
  if alphaEq 1024 t (f.mul a b) then f.rounded (u * v) f.one
  else if alphaEq 1024 t (f.add a b) || alphaEq 1024 t (f.sub a b) then f.rounded (u + v) 1
  else if alphaEq 1024 t (f.div a b) then
    f.rounded (u * f.one) (f.divisor pos neg b)
  else none

def un (f : FloatBounds) (t a : HolTerm) (u : Nat) : Option Nat :=
  if alphaEq 1024 t (f.unary "neg" a) || alphaEq 1024 t (f.unary "abs" a) then some u
  else if alphaEq 1024 t (f.unary "round" a) then some (min f.largest (u + f.one))
  else if alphaEq 1024 t (f.unary "sin" a) || alphaEq 1024 t (f.unary "cos" a) then some f.one
  else none

/-- No implicit finiteness of logical variables, function results or array
    elements. Premises come from the current path or a checked theorem. -/
def bound (f : FloatBounds) (les : List HolLin) (pos neg : List HolTerm) : Nat → HolTerm → Option Nat
  | 0, _ => none
  | n+1, t =>
    match f.constant t with
    | some i => some i.natAbs
    | none =>
      -- A separately proved `isFinite` for an intermediate value must
      -- not hide a tighter bound obtained by following its operands.
      let derived := match t with
        | .app (.app _ a) b => do
          let u ← f.bound les pos neg n a
          let v ← f.bound les pos neg n b
          f.binary pos neg t a b u v
        | .app _ a =>
          if alphaEq 1024 t (f.unary "sqrt" a) && f.constant f.zero == some 0 then
            (f.squares (f.bound les pos neg n) n a).map fun _ => f.largest
          else do
            let u ← f.bound les pos neg n a
            f.un t a u
        | _ => none
      match derived with
      | some u => some (min u (f.limit pos neg t))
      | none =>
        if pos.any (alphaEq 1024 (f.finite t)) || basicFinite les pos (f.finite t) then some (f.limit pos neg t)
        else none

/-- A literal has a signed value. For other finite terms, use the upper
    endpoint on the left of a comparison and the lower one on the right. -/
def edge (f : FloatBounds) (les : List HolLin) (pos neg : List HolTerm) (n : Nat)
    (lower : Bool) (x : HolTerm) : Option Int :=
  (f.constant x).orElse fun _ => (f.bound les pos neg n x).map fun (u : Nat) =>
    if lower then -(u : Int) else (u : Int)

/-- To prove a comparison, separate the upper edge of the left from the
    lower edge of the right. To refute it, check the opposite edges. Both
    sides must be finite, including for a negated strict comparison. -/
def compareBound (f : FloatBounds) (les : List HolLin) (pos neg : List HolTerm) (n : Nat)
    (affirm : Bool) (t : HolTerm) : Bool :=
  match t with
  | .app (.app _ a) b =>
    match f.edge les pos neg n (!affirm) a, f.edge les pos neg n affirm b with
    | some l, some r => ((decide (l ≤ r) == affirm) && alphaEq 1024 t (f.le a b)) ||
                        ((decide (l < r) == affirm) && alphaEq 1024 t (f.lt a b))
    | _, _ => false
  | _ => false

/-- A proven divisor floor can also discharge the separate nonzero VC. -/
def separated (f : FloatBounds) (les : List HolLin) (pos neg : List HolTerm) (n : Nat)
    (x y : HolTerm) : Bool :=
  match f.constant y with
  | some i => i.natAbs < f.divisor pos neg x && (f.bound les pos neg n x).isSome
  | none => false

end FloatBounds

def distinctFloatLits (a b : HolTerm) : Bool := bounds64.distinct a b || bounds32.distinct a b

/-- Decide an atom at the given polarity; never infer an operand's finiteness from the
    very operation being checked. -/
def knownFloat (affirm : Bool) (fuel : Nat) (les : List HolLin) (pos neg : List HolTerm) (t : HolTerm) : Bool :=
  match t with
  | .eq a b => !affirm && (bounds32.separated les pos neg fuel a b || bounds64.separated les pos neg fuel a b
    || bounds32.separated les pos neg fuel b a || bounds64.separated les pos neg fuel b a)
  | .app (.const "Float.isFinite" (.arrow .float .bool)) x => affirm && (bounds64.bound les pos neg fuel x).isSome
  | .app (.const "Float32.isFinite" (.arrow (.adt "Float32" []) .bool)) x => affirm && (bounds32.bound les pos neg fuel x).isSome
  | .app (.app (.const "Float.le" _) _) _ | .app (.app (.const "Float.lt" _) _) _ => bounds64.compareBound les pos neg fuel affirm t
  | .app (.app (.const "Float32.le" _) _) _ | .app (.app (.const "Float32.lt" _) _) _ => bounds32.compareBound les pos neg fuel affirm t
  | _ => false

/-- Canonical term order lets `tightenHolLin` see `a ≠ b` in either direction. -/
def rankDiff (ka kb : String) : HolLin :=
  let a := { const := 0, terms := [(ka, 1)] : HolLin }
  let b := { const := 0, terms := [(kb, 1)] : HolLin }
  if ka < kb then holLinSub a b else holLinNeg (holLinSub b a)

/-- Each cut is either a disequality (`true`) or a weak upper bound by zero.
    Check both the typed comparison and finiteness before using total order,
    including when negating a comparison. -/
def FloatOrder.cuts (o : FloatOrder) (les : List HolLin) (pos : List HolTerm)
    (affirm : Bool) (t : HolTerm) : List (Bool × HolLin) :=
  let finite (x : HolTerm) := pos.any (alphaEq 1024 (o.finite x)) || knownFloat true 16 les pos [] (o.finite x)
  let args? := match t with
    | .app (.app _ a) b | .eq a b => some (a,b)
    | _ => none
  match args? with
  | none => []
  | some (a,b) =>
    if finite a && finite b then
      match holTermKeyChecked 1024 a, holTermKeyChecked 1024 b with
      | .ok ka, .ok kb =>
        let d := rankDiff ka kb
        let strict := fun x => holLinAdd x { const := 1, terms := [] }
        if alphaEq 1024 t (o.lt a b) then [(false, if affirm then strict d else holLinNeg d)]
        else if alphaEq 1024 t (o.le a b) then [(false, if affirm then d else strict (holLinNeg d))]
        else if alphaEq 1024 t (.eq a b) then
          if affirm then [(false, d), (false, holLinNeg d)] else [(true, d)]
        else []
      | _, _ => []
    else []

def FloatOrder.clash (o : FloatOrder) (les : List HolLin) (pos neg : List HolTerm) : Bool :=
  let cmp := fun t => match t with
    | .app (.app (.const n _) _) _ => ["Float.lt", "Float.le", "Float32.lt", "Float32.le"].contains n
    | _ => false
  if !(pos.any cmp || neg.any cmp) then false else
    let cs := pos.flatMap (o.cuts les pos true) ++ neg.flatMap (o.cuts les pos false)
    let vs := (cs.flatMap fun c => c.2.terms.map Prod.fst).eraseDups
    fmLoop ((cs.filter Prod.fst).map Prod.snd) vs ((cs.filter (fun c => !c.1)).map Prod.snd)

/-- Extract conjunctive literals from a list of assumed formulas into `ArithFacts`,
    splitting disjunctions via a bounded branch search (`branchFuel`).
    Strictly fail-closed: any key/term/fuel error returns `false` (cannot refute). -/
def refuteFormulaList (branchFuel : Nat) (todo : List HolTerm) (facts : ArithFacts) : Bool :=
  if facts.contradiction then true
  else
    match todo with
    | [] =>
      let propClash :=
        facts.posAtoms.any (fun p => facts.negAtoms.any (fun n => alphaEq 1024 p n))
        || facts.neqPairs.any (fun (a, b) => alphaEq 1024 a b)
        || facts.neqPairs.any (fun (a, b) =>
            facts.eqPairs.any (fun (x, y) =>
              (alphaEq 1024 a x && alphaEq 1024 b y) || (alphaEq 1024 a y && alphaEq 1024 b x)))
      if propClash then true
      else
        let les1 := tightenHolLin (tightenHolLin facts.leZeros facts.neqZeros) facts.neqZeros
        if hasConstClash les1 then true
        else
          if facts.eqPairs.any (fun (a, b) => distinctFloatLits a b) ||
             facts.negAtoms.any (knownFloat true 16 les1 facts.posAtoms facts.negAtoms) ||
             facts.posAtoms.any (knownFloat false 16 les1 facts.posAtoms facts.negAtoms) ||
             order64.clash les1 facts.posAtoms facts.negAtoms ||
             order32.clash les1 facts.posAtoms facts.negAtoms then true
          else
            let mulTerms := (facts.posAtoms ++ facts.negAtoms).foldl (fun acc t => acc ++ collectMulTerms 64 t) []
            let lesWithMul := mulTerms.foldl (fun acc (mt, a, b) =>
              match termToHolLinChecked 64 a, termToHolLinChecked 64 b, holTermKeyChecked 1024 mt with
              | .ok la, .ok lb, .ok k =>
                match la.terms, lb.terms with
                | [(ka, 1)], [(kb, 1)] =>
                  if la.const == 0 && lb.const == 0 then
                    let (loA?, hiA?) := getHolLinBounds acc ka
                    let (loB?, hiB?) := getHolLinBounds acc kb
                    match loA?, hiA?, loB?, hiB? with
                    | some loA, some hiA, some loB, some hiB =>
                      let p1 := loA * loB
                      let p2 := loA * hiB
                      let p3 := hiA * loB
                      let p4 := hiA * hiB
                      let mn := min (min p1 p2) (min p3 p4)
                      let mx := max (max p1 p2) (max p3 p4)
                      { const := mn, terms := [(k, -1)] } :: { const := -mx, terms := [(k, 1)] } :: acc
                    | _, _, _, _ => acc
                  else acc
                | _, _ => acc
              | _, _, _ => acc) les1
            let divModTerms := (facts.posAtoms ++ facts.negAtoms).foldl (fun acc t => acc ++ collectDivModTerms 64 t) []
            let lesWithDivMod := (innerFirstUnique (fun x y => alphaEq 128 x.1 y.1) divModTerms).foldl (fun acc (dt, isMod, a, b) =>
              match termToHolLinChecked 64 a, termToHolLinChecked 64 b, holTermKeyChecked 1024 dt with
              | .ok la, .ok lb, .ok k =>
                let (loA?, hiA?) := getLinBounds acc la
                let (loB?, hiB?) := divisorBounds acc lb
                match loB? with
                | some loB =>
                  if loB >= 1 then
                    if isMod then
                      let acc1 := { const := 0, terms := [(k, -1)] } ::
                        holLinAdd { const := 1, terms := [(k, 1)] } (holLinNeg lb) :: acc
                      addRemainderEq a b la k loB hiB? <| match hiB? with
                      | some hiB => { const := -(hiB - 1), terms := [(k, 1)] } :: acc1
                      | none => acc1
                    else
                      let acc1 :=
                        match loA? with
                        | some loA =>
                          if loA >= 0 then
                            { const := 0, terms := [(k, -1)] } ::
                            holLinAdd { const := 0, terms := [(k, 1)] } (holLinNeg la) :: acc
                          else acc
                        | none => acc
                      let acc2 :=
                        match loA?, hiB? with
                        | some loA, some hiB =>
                          if loB == hiB then
                            { const := Int.ediv loA loB, terms := [(k, -1)] } :: acc1
                          else acc1
                        | _, _ => acc1
                      let acc2 := addQuotientBounds la k loB hiB? acc2
                      match hiA?, hiB? with
                      | some hiA, some hiB =>
                        if loB == hiB then
                          { const := -(Int.ediv hiA loB), terms := [(k, 1)] } :: acc2
                        else if hiA >= 0 then
                          { const := -(Int.ediv hiA loB), terms := [(k, 1)] } :: acc2
                        else acc2
                      | some hiA, none =>
                        if hiA >= 0 then
                          { const := -(Int.ediv hiA loB), terms := [(k, 1)] } :: acc2
                        else acc2
                      | none, _ => acc2
                  else acc
                | none => acc
              | _, _, _ => acc) (guardedProducts mulTerms divModTerms lesWithMul)
            let allVars := lesWithDivMod.foldl (fun acc e =>
              e.terms.foldl (fun a (k, _) => if a.contains k then a else k :: a) acc) []
            intervalClash lesWithDivMod facts.leZeros || fmLoop facts.neqZeros allVars lesWithDivMod
    | cur :: rest =>
      match branchFuel with
      | 0 => false
      | bf' + 1 =>
        let facts0 :=
          match collectNonNegAtomsChecked 128 cur with
          | .ok nonNegs => nonNegs.foldl (fun f e => addLeZero e f) facts
          | .error _ => facts
        let earlyClash :=
          facts0.posAtoms.any (fun p => facts0.negAtoms.any (fun n => alphaEq 1024 p n))
        if earlyClash then true
        else
        match splitIteInTerm? 64 cur with
        | some (c, onT, onF) =>
          if facts0.posAtoms.any (fun p => alphaEq 1024 p c) then
            refuteFormulaList bf' (onT :: rest) facts0
          else if facts0.negAtoms.any (fun n => alphaEq 1024 n c) then
            refuteFormulaList bf' (onF :: rest) facts0
          else
            refuteFormulaList bf' (c :: onT :: rest) facts0
            && refuteFormulaList bf' (.not c :: onF :: rest) facts0
        | none =>
        match cur with
        | .boolLit true => refuteFormulaList bf' rest facts0
        | .boolLit false => true
        | .not (.boolLit true) => true
        | .not (.boolLit false) => refuteFormulaList bf' rest facts0
        | .not (.not p) => refuteFormulaList bf' (p :: rest) facts0
        | .and p q => refuteFormulaList bf' (p :: q :: rest) facts0
        | .not (.or p q) => refuteFormulaList bf' (.not p :: .not q :: rest) facts0
        | .not (.imp p q) => refuteFormulaList bf' (p :: .not q :: rest) facts0
        | .or p q =>
          refuteFormulaList bf' (p :: rest) facts0 && refuteFormulaList bf' (q :: rest) facts0
        | .imp p q =>
          refuteFormulaList bf' (.not p :: rest) facts0 && refuteFormulaList bf' (q :: rest) facts0
        | .not (.and p q) =>
          refuteFormulaList bf' (.not p :: rest) facts0 && refuteFormulaList bf' (.not q :: rest) facts0
        | .lt a b =>
          match termToHolLinChecked 64 a, termToHolLinChecked 64 b with
          | .ok la, .ok lb =>
            let diff := holLinAdd (holLinSub la lb) { const := 1, terms := [] }
            refuteFormulaList bf' rest (addLeZero diff { facts0 with posAtoms := cur :: facts0.posAtoms })
          | _, _ => refuteFormulaList bf' rest { facts0 with posAtoms := cur :: facts0.posAtoms }
        | .le a b =>
          match termToHolLinChecked 64 a, termToHolLinChecked 64 b with
          | .ok la, .ok lb =>
            let diff := holLinSub la lb
            refuteFormulaList bf' rest (addLeZero diff { facts0 with posAtoms := cur :: facts0.posAtoms })
          | _, _ => refuteFormulaList bf' rest { facts0 with posAtoms := cur :: facts0.posAtoms }
        | .not (.lt a b) =>
          match termToHolLinChecked 64 a, termToHolLinChecked 64 b with
          | .ok la, .ok lb =>
            let diff := holLinSub lb la
            refuteFormulaList bf' rest (addLeZero diff { facts0 with negAtoms := .lt a b :: facts0.negAtoms })
          | _, _ => refuteFormulaList bf' rest { facts0 with negAtoms := .lt a b :: facts0.negAtoms }
        | .not (.le a b) =>
          match termToHolLinChecked 64 a, termToHolLinChecked 64 b with
          | .ok la, .ok lb =>
            let diff := holLinAdd (holLinSub lb la) { const := 1, terms := [] }
            refuteFormulaList bf' rest (addLeZero diff { facts0 with negAtoms := .le a b :: facts0.negAtoms })
          | _, _ => refuteFormulaList bf' rest { facts0 with negAtoms := .le a b :: facts0.negAtoms }
        | .eq (.charLit c1) (.charLit c2) =>
          if c1 == c2 then refuteFormulaList bf' rest facts0 else true
        | .eq (.strLit s1) (.strLit s2) =>
          if s1 == s2 then refuteFormulaList bf' rest facts0 else true
        | .eq a b =>
          if holTermTy? 1024 a == some .int then
            match termToHolLinChecked 64 a, termToHolLinChecked 64 b with
            | .ok la, .ok lb =>
              let diff := holLinSub la lb
              let f1 := addLeZero diff (addLeZero (holLinNeg diff) facts0)
              refuteFormulaList bf' rest { f1 with posAtoms := cur :: f1.posAtoms, eqPairs := (a, b) :: f1.eqPairs }
            | _, _ =>
              refuteFormulaList bf' rest { facts0 with posAtoms := cur :: facts0.posAtoms, eqPairs := (a, b) :: facts0.eqPairs }
          else if holTermTy? 1024 a == some .bool then
            match b with
            | .boolLit true => refuteFormulaList bf' (a :: rest) { facts0 with eqPairs := (a, b) :: facts0.eqPairs }
            | .boolLit false => refuteFormulaList bf' (.not a :: rest) { facts0 with eqPairs := (a, b) :: facts0.eqPairs }
            | _ => refuteFormulaList bf' rest { facts0 with posAtoms := cur :: facts0.posAtoms, eqPairs := (a, b) :: facts0.eqPairs }
          else
            refuteFormulaList bf' rest { facts0 with posAtoms := cur :: facts0.posAtoms, eqPairs := (a, b) :: facts0.eqPairs }
        | .not (.eq (.charLit c1) (.charLit c2)) =>
          if c1 == c2 then true else refuteFormulaList bf' rest facts0
        | .not (.eq (.strLit s1) (.strLit s2)) =>
          if s1 == s2 then true else refuteFormulaList bf' rest facts0
        | .not (.eq a b) =>
          if holTermTy? 1024 a == some .int then
            match termToHolLinChecked 64 a, termToHolLinChecked 64 b with
            | .ok la, .ok lb =>
              let diff := holLinSub la lb
              let f1 := addNeqZero diff facts0
              refuteFormulaList bf' rest { f1 with negAtoms := .eq a b :: f1.negAtoms, neqPairs := (a, b) :: f1.neqPairs }
            | _, _ =>
              refuteFormulaList bf' rest { facts0 with negAtoms := .eq a b :: facts0.negAtoms, neqPairs := (a, b) :: facts0.neqPairs }
          else if holTermTy? 1024 a == some .bool then
            match b with
            | .boolLit true => refuteFormulaList bf' (.not a :: rest) { facts0 with neqPairs := (a, b) :: facts0.neqPairs }
            | .boolLit false => refuteFormulaList bf' (a :: rest) { facts0 with neqPairs := (a, b) :: facts0.neqPairs }
            | _ => refuteFormulaList bf' rest { facts0 with negAtoms := .eq a b :: facts0.negAtoms, neqPairs := (a, b) :: facts0.neqPairs }
          else
            refuteFormulaList bf' rest { facts0 with negAtoms := .eq a b :: facts0.negAtoms, neqPairs := (a, b) :: facts0.neqPairs }
        | .not p =>
          refuteFormulaList bf' rest { facts0 with negAtoms := p :: facts0.negAtoms }
        | .ite c t1 t2 =>
          refuteFormulaList bf' (c :: t1 :: rest) facts0
          && refuteFormulaList bf' (.not c :: t2 :: rest) facts0
        | other =>
          refuteFormulaList bf' rest { facts0 with posAtoms := other :: facts0.posAtoms }

/-- Sound LCF decision rule for propositional + linear integer + interval + disequality +
    finite-Float + length non-negativity goals: proves `hyps ⊢ goal` via refutation of `hyps ∧ ¬goal`. -/
def Thm.arithDecide (hyps : List HolTerm) (goal : HolTerm) : Except String Thm := do
  let gTy <- holTermWellTyped none goal
  if gTy != .bool then
    .error s!"Thm.arithDecide: goal is not Bool: {goal.render}"
  else do
    for h in hyps do
      let hTy <- holTermWellTyped none h
      if hTy != .bool then
        throw "Thm.arithDecide: hypothesis is not Bool"
    let _ <- checkConsistentVarTypes 1024 (goal :: hyps)
    let fuel := max 128 (hyps.length * 4 + 96)
    if refuteFormulaList fuel (hyps ++ [.not goal]) ArithFacts.empty then
      .ok (Thm.mk hyps goal)
    else
      .error s!"arith failed to discharge goal: {goal.render}"

/-!
### Derived LCF Tactics (built strictly ON TOP of the primitive rules above — NEVER call `Thm.mk`!)
-/

/-- Discharge any extra hypotheses in `th` (e.g. from unfolding a `requires`-guarded recursive
    definition) using `curHyps` via `Thm.arithDecide` + `Thm.impIntro` + `Thm.mp`. -/
def dischargeExtraHyps (curHyps : List HolTerm) (th : Thm) : Except String Thm :=
  th.hyps.foldlM (fun curTh h =>
    if curHyps.any (fun ch => alphaEq 1024 ch h) then .ok curTh
    else do
      let thH <- Thm.arithDecide curHyps h
      let thImp <- Thm.impIntro h curTh
      Thm.mp thImp thH) th

/-- Extend `env` with the type arguments that turn `pat` into `ty`. This only searches: `Thm.typeInst` and
    `Thm.forallElim` check every instance built from the result. -/
def matchHolTy (fuel : Nat) (env : List (String × HolTy)) (pat ty : HolTy) : Option (List (String × HolTy)) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let all (ps ts : List HolTy) : Option (List (String × HolTy)) :=
      if ps.length != ts.length then none
      else (ps.zip ts).foldlM (fun e (p, t) => matchHolTy fuel' e p t) env
    match pat, ty with
    | .tvar n, _ =>
      match env.find? (fun (k, _) => k == n) with
      | some (_, prev) => if prev == ty then some env else none
      | none => some ((n, ty) :: env)
    | .array p, .array t | .arena p, .arena t => matchHolTy fuel' env p t
    | .tuple ps, .tuple ts => all ps ts
    | .adt n ps, .adt m ts => if n == m then all ps ts else none
    | .arrow a b, .arrow c d => all [a, b] [c, d]
    | _, _ => if pat == ty then some env else none

/-- `f args = body` for `f` used at type `fnTy`, which may be an instance of its declared type. The
    equation is proved for arbitrary arguments at the declared type, generalized, and then instantiated. -/
def unfoldDefAt (thy : HolTheory) (fnName : String) (fnTy : HolTy) (args : List HolTerm) : Except String Thm :=
  match thy.findDef fnName with
  | none => Thm.defUnfold thy fnName args
  | some defn =>
    let declTy := defn.params.foldr (fun (_, pty) acc => HolTy.arrow pty acc) defn.retTy
    if declTy == fnTy then Thm.defUnfold thy fnName args
    else
      match matchHolTy 64 [] declTy fnTy with
      | none => .error s!"cannot use `{fnName} : {declTy.render}` at type `{fnTy.render}`"
      | some env => do
        let eq0 <- Thm.defUnfold thy fnName (defn.params.map (fun (n, t) => .var n t))
        -- A precondition mentions the parameters, so move it into the conclusion while generalizing them.
        let guarded <- eq0.hyps.foldlM (fun th h => Thm.impIntro h th) eq0
        let general <- defn.params.foldrM (fun (n, t) th => Thm.forallIntro n t th) guarded
        let typed <- Thm.typeInst env general
        let instd <- args.foldlM (fun th a => Thm.forallElim a th) typed
        eq0.hyps.foldlM (fun th _ =>
          match th.concl with
          | .imp p _ => do Thm.mp th (<- Thm.assume p)
          | _ => .error s!"internal: lost the precondition of `{fnName}` while unfolding it") instd

/-- Unfold all top-level calls to `fnNames` inside `t`, returning `(t', Thm : Γ ⊢ t = t')`. -/
def unfoldTermWithProof (fuel : Nat) (thy : HolTheory) (fnNames : List String) (t : HolTerm) :
    Except String (HolTerm × Thm) :=
  match fuel with
  | 0 => do
    let th <- Thm.refl t
    return (t, th)
  | fuel' + 1 =>
    let rec collectAppSpine (cur : HolTerm) (acc : List HolTerm) : HolTerm × List HolTerm :=
      match cur with
      | .app f a => collectAppSpine f (a :: acc)
      | head => (head, acc)
    let (head, args) := collectAppSpine t []
    match head with
    | .const fn fnTy =>
      if fnNames.contains fn then
        match thy.findDef fn with
        | some defn =>
          if args.length == defn.params.length then do
            let th0 <- Thm.refl t
            let (tArgs, thArgs, args') <-
              (List.range args.length).foldlM
                (fun (acc : HolTerm × Thm × List HolTerm) idx =>
                  let (curT, curTh, curArgs) := acc
                  match curArgs[idx]? with
                  | none => pure acc
                  | some a => do
                    let (a', thA) <- unfoldTermWithProof fuel' thy fnNames a
                    let nextArgs := curArgs.set idx a'
                    let nextT := HolTerm.mkAppChain head nextArgs
                    let thStep <- Thm.rewriteTerm thA curT nextT
                    let thComb <- Thm.trans curTh thStep
                    pure (nextT, thComb, nextArgs))
                (t, th0, args)
            let thDef <- unfoldDefAt thy fn fnTy args'
            let thAll <- Thm.trans thArgs thDef
            match thDef.concl with
            | .eq _ rhs => return (rhs, thAll)
            | _ => return (tArgs, thArgs)
          else do let th <- Thm.refl t; return (t, th)
        | none => do let th <- Thm.refl t; return (t, th)
      else do
        let th0 <- Thm.refl t
        let (tArgs, thArgs, _) <-
          (List.range args.length).foldlM
            (fun (acc : HolTerm × Thm × List HolTerm) idx =>
              let (curT, curTh, curArgs) := acc
              match curArgs[idx]? with
              | none => pure acc
              | some a => do
                let (a', thA) <- unfoldTermWithProof fuel' thy fnNames a
                let nextArgs := curArgs.set idx a'
                let nextT := HolTerm.mkAppChain head nextArgs
                let thStep <- Thm.rewriteTerm thA curT nextT
                let thComb <- Thm.trans curTh thStep
                pure (nextT, thComb, nextArgs))
            (t, th0, args)
        return (tArgs, thArgs)
    | _ =>
      let rewriteSub (tCur : HolTerm) (sub : HolTerm) (rebuild : HolTerm -> HolTerm) :
          Except String (HolTerm × Thm) := do
        let (sub', thSub) <- unfoldTermWithProof fuel' thy fnNames sub
        let tNext := rebuild sub'
        let thEq <- Thm.rewriteTerm thSub tCur tNext
        return (tNext, thEq)
      match t with
      | .eq l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .eq x r)
        match t1 with
        | .eq l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .eq l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .and l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .and x r)
        match t1 with
        | .and l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .and l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .or l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .or x r)
        match t1 with
        | .or l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .or l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .imp l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .imp x r)
        match t1 with
        | .imp l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .imp l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .add l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .add x r)
        match t1 with
        | .add l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .add l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .sub l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .sub x r)
        match t1 with
        | .sub l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .sub l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .mul l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .mul x r)
        match t1 with
        | .mul l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .mul l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .ediv l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .ediv x r)
        match t1 with
        | .ediv l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .ediv l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .emod l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .emod x r)
        match t1 with
        | .emod l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .emod l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .app l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .app x r)
        match t1 with
        | .app l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .app l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .lt l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .lt x r)
        match t1 with
        | .lt l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .lt l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .le l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .le x r)
        match t1 with
        | .le l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .le l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .not p => rewriteSub t p HolTerm.not
      | .neg p => rewriteSub t p HolTerm.neg
      | .ite c a b => do
        let (t1, th1) <- rewriteSub t c (fun x => .ite x a b)
        match t1 with
        | .ite c' _ _ =>
          let (t2, th2) <- rewriteSub t1 a (fun x => .ite c' x b)
          match t2 with
          | .ite c'' a' _ =>
            let (t3, th3) <- rewriteSub t2 b (fun x => .ite c'' a' x)
            let th12 <- Thm.trans th1 th2
            let thAll <- Thm.trans th12 th3
            return (t3, thAll)
          | _ => return (t2, th2)
        | _ => return (t1, th1)
      | .matchCtor s adt arms ty =>
        rewriteSub t s (fun x => .matchCtor x adt arms ty)
      | .ctorApp adt cn cargs ty => do
        let th0 <- Thm.refl t
        let (finT, finTh, _) <-
          (List.range cargs.length).foldlM
            (fun (acc : HolTerm × Thm × List HolTerm) idx =>
              let (curT, curTh, curArgs) := acc
              match curArgs[idx]? with
              | none => pure acc
              | some a => do
                let (a', thA) <- unfoldTermWithProof fuel' thy fnNames a
                let nextArgs := curArgs.set idx a'
                let nextT := HolTerm.ctorApp adt cn nextArgs ty
                let thStep <- Thm.rewriteTerm thA curT nextT
                let thComb <- Thm.trans curTh thStep
                pure (nextT, thComb, nextArgs))
            (t, th0, cargs)
        return (finT, finTh)
      | _ => do
        let th <- Thm.refl t
        return (t, th)

/-- Reduce `matchCtor` on concrete constructors (reducing scrutinees first!), `ite` on
    `True`/`False` (reducing conditions first!), and beta redexes, producing a verified
    equality proof `[] ⊢ t = t'`. -/
def reduceTermWithProof (fuel : Nat) (thy : HolTheory) (t : HolTerm) :
    Except String (HolTerm × Thm) :=
  match fuel with
  | 0 => do let th <- Thm.refl t; return (t, th)
  | fuel' + 1 =>
    let redBin (l r : HolTerm) (mk : HolTerm -> HolTerm -> HolTerm) : Except String (HolTerm × Thm) := do
      let (l', thL) <- reduceTermWithProof fuel' thy l
      let t1 := mk l' r
      let th1 <- Thm.rewriteTerm thL t t1
      let (r', thR) <- reduceTermWithProof fuel' thy r
      let t2 := mk l' r'
      let th2 <- Thm.rewriteTerm thR t1 t2
      let thAll <- Thm.trans th1 th2
      return (t2, thAll)
    let redUn (a : HolTerm) (mk : HolTerm -> HolTerm) : Except String (HolTerm × Thm) := do
      let (a', thA) <- reduceTermWithProof fuel' thy a
      let t1 := mk a'
      let th1 <- Thm.rewriteTerm thA t t1
      return (t1, th1)
    match t with
    | .matchCtor s adt arms ty => do
      let (s', thS) <- reduceTermWithProof fuel' thy s
      let t1 := HolTerm.matchCtor s' adt arms ty
      let th1 <- Thm.rewriteTerm thS t t1
      match s' with
      | .ctorApp _ _ _ _ => do
        let thM <- Thm.matchReduce thy t1
        let th1M <- Thm.trans th1 thM
        match thM.concl with
        | .eq _ rhs =>
          let (rhs', th2) <- reduceTermWithProof fuel' thy rhs
          let thAll <- Thm.trans th1M th2
          return (rhs', thAll)
        | _ => return (t1, th1M)
      | _ => return (t1, th1)
    | .ite c onT onF => do
      let (c', thC) <- reduceTermWithProof fuel' thy c
      let t1 := HolTerm.ite c' onT onF
      let th1 <- Thm.rewriteTerm thC t t1
      match c' with
      | .boolLit true => do
        let thI <- Thm.iteTrue onT onF
        let th1I <- Thm.trans th1 thI
        let (onT', th2) <- reduceTermWithProof fuel' thy onT
        let thAll <- Thm.trans th1I th2
        return (onT', thAll)
      | .boolLit false => do
        let thI <- Thm.iteFalse onT onF
        let th1I <- Thm.trans th1 thI
        let (onF', th2) <- reduceTermWithProof fuel' thy onF
        let thAll <- Thm.trans th1I th2
        return (onF', thAll)
      | _ => do
        let (onT', thT) <- reduceTermWithProof fuel' thy onT
        let t2 := HolTerm.ite c' onT' onF
        let th2 <- Thm.rewriteTerm thT t1 t2
        let (onF', thF) <- reduceTermWithProof fuel' thy onF
        let t3 := HolTerm.ite c' onT' onF'
        let th3 <- Thm.rewriteTerm thF t2 t3
        let th12 <- Thm.trans th1 th2
        let thAll <- Thm.trans th12 th3
        return (t3, thAll)
    | .app f a => do
      let (f', thF) <- reduceTermWithProof fuel' thy f
      let t1 := HolTerm.app f' a
      let th1 <- Thm.rewriteTerm thF t t1
      let (a', thA) <- reduceTermWithProof fuel' thy a
      let t2 := HolTerm.app f' a'
      let th2 <- Thm.rewriteTerm thA t1 t2
      let th12 <- Thm.trans th1 th2
      match f' with
      | .lam v vty b => do
        let thB <- Thm.beta v vty b a'
        let th12B <- Thm.trans th12 thB
        match thB.concl with
        | .eq _ rhs =>
          let (rhs', th3) <- reduceTermWithProof fuel' thy rhs
          let thAll <- Thm.trans th12B th3
          return (rhs', thAll)
        | _ => return (t2, th12B)
      | _ => return (t2, th12)
    | .eq l r => redBin l r HolTerm.eq
    | .and l r => redBin l r HolTerm.and
    | .or l r => redBin l r HolTerm.or
    | .imp l r => redBin l r HolTerm.imp
    | .add l r => redBin l r HolTerm.add
    | .sub l r => redBin l r HolTerm.sub
    | .mul l r => redBin l r HolTerm.mul
    | .ediv l r => redBin l r HolTerm.ediv
    | .emod l r => redBin l r HolTerm.emod
    | .lt l r => redBin l r HolTerm.lt
    | .le l r => redBin l r HolTerm.le
    | .not a => redUn a HolTerm.not
    | .neg a => redUn a HolTerm.neg
    | .ctorApp adt cn cargs ty => do
      let th0 <- Thm.refl t
      let (finT, finTh, _) <-
        (List.range cargs.length).foldlM
          (fun (acc : HolTerm × Thm × List HolTerm) idx =>
            let (curT, curTh, curArgs) := acc
            match curArgs[idx]? with
            | none => pure acc
            | some a => do
              let (a', thA) <- reduceTermWithProof fuel' thy a
              let nextArgs := curArgs.set idx a'
              let nextT := HolTerm.ctorApp adt cn nextArgs ty
              let thStep <- Thm.rewriteTerm thA curT nextT
              let thComb <- Thm.trans curTh thStep
              pure (nextT, thComb, nextArgs))
          (t, th0, cargs)
      return (finT, finTh)
    | _ => do
      let th <- Thm.refl t
      return (t, th)

/-- Derived LCF `arith` tactic: peels leading `forall`s (with capture-avoiding fresh rename) and
    `imp`s via `Thm.forallIntro` / `Thm.impIntro`, then closes the quantifier-free body with
    `Thm.arithDecide`. -/
def tacticArith (hyps : List HolTerm) (goal : HolTerm) : Except String Thm :=
  let rec solve (fuel : Nat) (curHyps : List HolTerm) (curGoal : HolTerm) : Except String Thm :=
    match fuel with
    | 0 => .error "tacticArith fuel exhausted"
    | fuel' + 1 =>
      match curGoal with
      | .forall v vty body => do
        let hypFvs <- curHyps.foldlM (fun acc h => do .ok (acc ++ (<- freeVarNamesChecked 1024 h))) []
        let (v', body') <-
          if hypFvs.contains v then do
            let bfvs <- freeVarNamesChecked 1024 body
            let fresh := freshAvoid v (hypFvs ++ bfvs)
            let b' <- substTermChecked 1024 v (.var fresh vty) body
            .ok (fresh, b')
          else .ok (v, body)
        let thBody <- solve fuel' curHyps body'
        Thm.forallIntro v' vty thBody
      | .imp p q => do
        let thQ <- solve fuel' (curHyps ++ [p]) q
        Thm.impIntro p thQ
      | _ => Thm.arithDecide curHyps curGoal
  solve 64 hyps goal

/-!
### Trusted LCF Reconstruction Engine (`rewrite`, `reduceArrayWithProof`, `grind`, `blast`)
Built strictly ON TOP of opaque `Thm.*` primitive rules — ZERO calls to `Thm.mk`!
-/

/-- Cut a proved fact `thFact : Γ ⊢ F` out of `thGoal : Δ ∪ {F} ⊢ G` via `Thm.impIntro` + `Thm.mp`. -/
def cutThm (thFact thGoal : Thm) : Except String Thm :=
  if thGoal.hyps.any (fun h => alphaEq 1024 h thFact.concl) then do
    let thImp <- Thm.impIntro thFact.concl thGoal
    Thm.mp thImp thFact
  else
    .ok thGoal

/-- Cut a dependency-ordered list of derived theorems out of `thGoal` (in reverse order). -/
def cutDerivedThms (derived : List Thm) (thGoal : Thm) : Except String Thm :=
  derived.reverse.foldlM (fun acc thF => cutThm thF acc) thGoal

/-- Peel leading universal quantifiers `∀ x1..xk. body` into `(binders, body)`. -/
def peelForalls (fuel : Nat) (t : HolTerm) : List (String × HolTy) × HolTerm :=
  match fuel with
  | 0 => ([], t)
  | fuel' + 1 =>
    match t with
    | .forall v vty b =>
      let (bs, body) := peelForalls fuel' b
      ((v, vty) :: bs, body)
    | _ => ([], t)

/-- Peel leading implications `P1 -> P2 -> ... -> C` into `(antecedents, conclusion)`. -/
def peelImps (fuel : Nat) (t : HolTerm) : List HolTerm × HolTerm :=
  match fuel with
  | 0 => ([], t)
  | fuel' + 1 =>
    match t with
    | .imp p q =>
      let (ps, c) := peelImps fuel' q
      (p :: ps, c)
    | _ => ([], t)

/-- First-order pattern matching of `pat` (with pattern variables `pvars`) against `target`.
    Checks type compatibility and alpha-equivalence consistency for repeated variables. -/
def matchHolTerm (fuel : Nat) (pvars : List (String × HolTy)) (pat target : HolTerm)
    (env : List (String × HolTerm)) : Option (List (String × HolTerm)) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match pat with
    | .var n ty =>
      match pvars.find? (fun (k, _) => k == n) with
      | some (_, pty) =>
        match holTermTy? 256 target with
        | some tty =>
          if tty != pty then none
          else
            match env.find? (fun (k, _) => k == n) with
            | some (_, prev) => if alphaEq 256 prev target then some env else none
            | none => some ((n, target) :: env)
        | none => none
      | none =>
        match target with
        | .var n2 ty2 => if n == n2 && ty == ty2 then some env else none
        | _ => none
    | .const n ty =>
      match target with
      | .const n2 ty2 => if n == n2 && ty == ty2 then some env else none
      | _ => none
    | .intLit a => match target with | .intLit b => if a == b then some env else none | _ => none
    | .boolLit a => match target with | .boolLit b => if a == b then some env else none | _ => none
    | .charLit a => match target with | .charLit b => if a == b then some env else none | _ => none
    | .strLit a => match target with | .strLit b => if a == b then some env else none | _ => none
    | .floatLit r1 _ => match target with | .floatLit r2 _ => if r1 == r2 then some env else none | _ => none
    | .app f1 a1 =>
      match target with
      | .app f2 a2 => do
        let e1 <- matchHolTerm fuel' pvars f1 f2 env
        matchHolTerm fuel' pvars a1 a2 e1
      | _ => none
    | .eq l1 r1 =>
      match target with
      | .eq l2 r2 => do
        let e1 <- matchHolTerm fuel' pvars l1 l2 env
        matchHolTerm fuel' pvars r1 r2 e1
      | _ => none
    | .and l1 r1 =>
      match target with
      | .and l2 r2 => do
        let e1 <- matchHolTerm fuel' pvars l1 l2 env
        matchHolTerm fuel' pvars r1 r2 e1
      | _ => none
    | .or l1 r1 =>
      match target with
      | .or l2 r2 => do
        let e1 <- matchHolTerm fuel' pvars l1 l2 env
        matchHolTerm fuel' pvars r1 r2 e1
      | _ => none
    | .imp l1 r1 =>
      match target with
      | .imp l2 r2 => do
        let e1 <- matchHolTerm fuel' pvars l1 l2 env
        matchHolTerm fuel' pvars r1 r2 e1
      | _ => none
    | .add l1 r1 =>
      match target with
      | .add l2 r2 => do
        let e1 <- matchHolTerm fuel' pvars l1 l2 env
        matchHolTerm fuel' pvars r1 r2 e1
      | _ => none
    | .sub l1 r1 =>
      match target with
      | .sub l2 r2 => do
        let e1 <- matchHolTerm fuel' pvars l1 l2 env
        matchHolTerm fuel' pvars r1 r2 e1
      | _ => none
    | .mul l1 r1 =>
      match target with
      | .mul l2 r2 => do
        let e1 <- matchHolTerm fuel' pvars l1 l2 env
        matchHolTerm fuel' pvars r1 r2 e1
      | _ => none
    | .ediv l1 r1 =>
      match target with
      | .ediv l2 r2 => do
        let e1 <- matchHolTerm fuel' pvars l1 l2 env
        matchHolTerm fuel' pvars r1 r2 e1
      | _ => none
    | .emod l1 r1 =>
      match target with
      | .emod l2 r2 => do
        let e1 <- matchHolTerm fuel' pvars l1 l2 env
        matchHolTerm fuel' pvars r1 r2 e1
      | _ => none
    | .lt l1 r1 =>
      match target with
      | .lt l2 r2 => do
        let e1 <- matchHolTerm fuel' pvars l1 l2 env
        matchHolTerm fuel' pvars r1 r2 e1
      | _ => none
    | .le l1 r1 =>
      match target with
      | .le l2 r2 => do
        let e1 <- matchHolTerm fuel' pvars l1 l2 env
        matchHolTerm fuel' pvars r1 r2 e1
      | _ => none
    | .not a1 => match target with | .not a2 => matchHolTerm fuel' pvars a1 a2 env | _ => none
    | .neg a1 => match target with | .neg a2 => matchHolTerm fuel' pvars a1 a2 env | _ => none
    | .ite c1 t1 e1 =>
      match target with
      | .ite c2 t2 e2 => do
        let eA <- matchHolTerm fuel' pvars c1 c2 env
        let eB <- matchHolTerm fuel' pvars t1 t2 eA
        matchHolTerm fuel' pvars e1 e2 eB
      | _ => none
    | .matchCtor src adt arms ty =>
      -- Record projections are single-branch matches. Instantiate the
      -- scrutinee (e.g. `f x` in `(f x).col.y`), never a bound field.
      -- Compare the complete arms, including which field was selected.
      match target with
      | .matchCtor dst _ _ _ =>
        if alphaEq 256 (.matchCtor dst adt arms ty) target then
          matchHolTerm fuel' pvars src dst env
        else none
      | _ => none
    | .ctorApp adt1 cn1 as1 ty1 =>
      match target with
      | .ctorApp adt2 cn2 as2 ty2 =>
        if adt1 != adt2 || cn1 != cn2 || ty1 != ty2 || as1.length != as2.length then none
        else (as1.zip as2).foldlM (fun acc (x, y) => matchHolTerm fuel' pvars x y acc) env
      | _ => none
    | _ =>
      if alphaEq 256 pat target then some env else none

/-- Instantiate all leading `∀` binders of `th` using `env` via `Thm.forallElim`. -/
def instForallThm (th : Thm) (binders : List (String × HolTy)) (env : List (String × HolTerm)) :
    Except String Thm :=
  binders.foldlM (fun cur (v, _) =>
    match env.find? (fun (k, _) => k == v) with
    | some (_, arg) => Thm.forallElim arg cur
    | none => .error s!"instForallThm: unbound quantifier variable `{v}`") th

/-- Automatically reduce `Array.length` / `Array.get` redexes over `Array.set`, `Array.push`,
    `Array.replicate`, `Array.append`, and `Array.swap` using our primitive LCF `Thm.arr*` axioms, and conversions of
    fixed-width integers to `Int` and back using `Thm.fixed*`, discharging
    bounds preconditions against `curHyps` (including nested `Array.length` reductions!). -/
def reduceArrayWithProof (fuel : Nat) (curHyps : List HolTerm) (t : HolTerm) :
    Except String (HolTerm × Thm) :=
  match fuel with
  | 0 => do let th <- Thm.refl t; return (t, th)
  | fuel' + 1 => do
    let dischargeArrHyp (thAx : Thm) : Except String Thm :=
      thAx.hyps.foldlM (fun curTh h =>
        if curHyps.any (fun ch => alphaEq 1024 ch h) then .ok curTh
        else
          match Thm.arithDecide curHyps h with
          | .ok thH =>
            do
              let thImp <- Thm.impIntro h curTh
              Thm.mp thImp thH
          | .error _ => do
            -- Nested `Array.length (Array.set/swap/push/replicate ...)` inside a bound hypothesis!
            let (hRed, thHEq) <- reduceArrayWithProof fuel' curHyps h
            let thHRed <- Thm.arithDecide curHyps hRed
            let thHSym <- Thm.sym thHEq
            let thH <- Thm.eqMp thHSym thHRed
            let thImp <- Thm.impIntro h curTh
            Thm.mp thImp thH) thAx
    let tryArrRedex (cur : HolTerm) : Option (HolTerm × Thm) :=
      let mkRed (r : Except String Thm) : Option (HolTerm × Thm) :=
        match r >>= dischargeArrHyp with
        | .ok th =>
          match th.concl with
          | .eq lhs rhs => if alphaEq 1024 lhs cur then some (rhs, th) else none
          | _ => none
        | .error _ => none
      match cur with
      | .app (.const "Array.length" _) (.ctorApp "_Array" "_Array" xs (.array ety)) =>
        mkRed (Thm.arrLenLiteral ety xs)
      | .app (.app (.const "Array.get" _) (.ctorApp "_Array" "_Array" xs (.array ety))) (.intLit i) =>
        if i < 0 then none else mkRed (Thm.arrGetLiteral ety xs i.toNat)
      -- `Array.length (Array.set a i v)`
      | .app (.const "Array.length" (.arrow (.array ety) .int))
             (.app (.app (.app (.const "Array.set" _) a) i) v) =>
        mkRed (Thm.arrLenSet ety a i v)
      -- `Array.length (Array.push a v)`
      | .app (.const "Array.length" (.arrow (.array ety) .int))
             (.app (.app (.const "Array.push" _) a) v) =>
        mkRed (Thm.arrLenPush ety a v)
      | .app (.const "Array.length" (.arrow (.array ety) .int))
             (.app (.app (.const "Array.append" _) xs) ys) =>
        mkRed (Thm.arrLenAppend ety xs ys)
      -- `Array.length (Array.replicate n v)`
      | .app (.const "Array.length" (.arrow (.array ety) .int))
             (.app (.app (.const "Array.replicate" _) n) v) =>
        mkRed (Thm.arrLenReplicate ety n v)
      -- `Array.length (Array.swap a i j)`
      | .app (.const "Array.length" (.arrow (.array ety) .int))
             (.app (.app (.app (.const "Array.swap" _) a) i) j) =>
        mkRed (Thm.arrLenSwap ety a i j)
      -- `Array.get (Array.set a i v) j`
      | .app (.app (.const "Array.get" (.arrow (.array ety) (.arrow .int _)))
                   (.app (.app (.app (.const "Array.set" _) a) i) v)) j =>
        mkRed (Thm.arrGetSet ety a i v j)
      -- `Array.get (Array.push a v) j`
      | .app (.app (.const "Array.get" (.arrow (.array ety) (.arrow .int _)))
                   (.app (.app (.const "Array.push" _) a) v)) j =>
        mkRed (Thm.arrGetPush ety a v j)
      | .app (.app (.const "Array.get" (.arrow (.array ety) (.arrow .int _)))
                   (.app (.app (.const "Array.append" _) xs) ys)) j =>
        mkRed (Thm.arrGetAppend ety xs ys j)
      -- `Array.get (Array.replicate n v) j`
      | .app (.app (.const "Array.get" (.arrow (.array ety) (.arrow .int _)))
                   (.app (.app (.const "Array.replicate" _) n) v)) j =>
        mkRed (Thm.arrGetReplicate ety n v j)
      -- `Array.get (Array.swap a i j) k`
      | .app (.app (.const "Array.get" (.arrow (.array ety) (.arrow .int _)))
                   (.app (.app (.app (.const "Array.swap" _) a) i) j)) k =>
        mkRed (Thm.arrGetSwap ety a i j k)
      -- `Int32.toInt (Int32.ofInt n)` and `Int32.ofInt (Int32.toInt x)`
      | .app (.const outer (.arrow outerTy _)) (.app (.const inner (.arrow innerTy _)) x) =>
        match holFixedInt? outerTy, holFixedInt? innerTy with
        | some f, _ => if outer == f.toInt && inner == f.ofInt then mkRed (Thm.fixedToIntOfInt outerTy x) else none
        | _, some f => if outer == f.ofInt && inner == f.toInt then mkRed (Thm.fixedOfIntToInt innerTy x) else none
        | _, _ => none
      | _ => none
    let redBin (l r : HolTerm) (mk : HolTerm -> HolTerm -> HolTerm) : Except String (HolTerm × Thm) := do
      let (l', thL) <- reduceArrayWithProof fuel' curHyps l
      let t1 := mk l' r
      let th1 <- Thm.rewriteTerm thL t t1
      let (r', thR) <- reduceArrayWithProof fuel' curHyps r
      let t2 := mk l' r'
      let th2 <- Thm.rewriteTerm thR t1 t2
      let thAll <- Thm.trans th1 th2
      return (t2, thAll)
    let redUn (a : HolTerm) (mk : HolTerm -> HolTerm) : Except String (HolTerm × Thm) := do
      let (a', thA) <- reduceArrayWithProof fuel' curHyps a
      let t1 := mk a'
      let th1 <- Thm.rewriteTerm thA t t1
      return (t1, th1)
    let (tSub, thSub) <-
      match t with
      | .app f a => redBin f a HolTerm.app
      | .eq l r => redBin l r HolTerm.eq
      | .and l r => redBin l r HolTerm.and
      | .or l r => redBin l r HolTerm.or
      | .imp l r => redBin l r HolTerm.imp
      | .add l r => redBin l r HolTerm.add
      | .sub l r => redBin l r HolTerm.sub
      | .mul l r => redBin l r HolTerm.mul
      | .ediv l r => redBin l r HolTerm.ediv
      | .emod l r => redBin l r HolTerm.emod
      | .lt l r => redBin l r HolTerm.lt
      | .le l r => redBin l r HolTerm.le
      | .not a => redUn a HolTerm.not
      | .neg a => redUn a HolTerm.neg
      | .ite c a b => do
        let (c', thC) <- reduceArrayWithProof fuel' curHyps c
        let t1 := HolTerm.ite c' a b
        let th1 <- Thm.rewriteTerm thC t t1
        let (a', thA) <- reduceArrayWithProof fuel' curHyps a
        let t2 := HolTerm.ite c' a' b
        let th2 <- Thm.rewriteTerm thA t1 t2
        let (b', thB) <- reduceArrayWithProof fuel' curHyps b
        let t3 := HolTerm.ite c' a' b'
        let th3 <- Thm.rewriteTerm thB t2 t3
        let th12 <- Thm.trans th1 th2
        let thAll <- Thm.trans th12 th3
        pure (t3, thAll)
      | .matchCtor s adt arms ty => do
        let (s', thS) <- reduceArrayWithProof fuel' curHyps s
        let t1 := HolTerm.matchCtor s' adt arms ty
        let th1 <- Thm.rewriteTerm thS t t1
        pure (t1, th1)
      | .ctorApp adt cn cargs ty => do
        let th0 <- Thm.refl t
        let (finT, finTh, _) <-
          (List.range cargs.length).foldlM
            (fun (acc : HolTerm × Thm × List HolTerm) idx =>
              let (curT, curTh, curArgs) := acc
              match curArgs[idx]? with
              | none => pure acc
              | some a => do
                let (a', thA) <- reduceArrayWithProof fuel' curHyps a
                let nextArgs := curArgs.set idx a'
                let nextT := HolTerm.ctorApp adt cn nextArgs ty
                let thStep <- Thm.rewriteTerm thA curT nextT
                let thComb <- Thm.trans curTh thStep
                pure (nextT, thComb, nextArgs))
            (t, th0, cargs)
        pure (finT, finTh)
      | _ => do let th <- Thm.refl t; pure (t, th)
    match tryArrRedex tSub with
    | some (tNext, thHere) =>
      let thAll <- Thm.trans thSub thHere
      -- A single guarded get may need the size of a whole chain of
      -- pushes or updates. Finish the length calculation inside the guard, before
      -- asking arithmetic. The newly exposed length is on a smaller array.
      if tNext matches .add (.app (.const "Array.length" _) (.app ..)) (.intLit 1)
          | .app (.const "Array.length" _) (.app ..) then
        let (u, eq) <- reduceArrayWithProof fuel' curHyps tNext
        return (u, <- Thm.trans thAll eq)
      return (tNext, thAll)
    | none => return (tSub, thSub)

/-- Discharge leading implication antecedents `P1 -> ... -> C` of `th` from `curHyps` via
    `Thm.assume` / `Thm.refl` / `Thm.arithDecide` + `Thm.mp`. Instantiation can
    expose a reducible array observation only in a premise, not in the goal. -/
def dischargeImpGuards (fuel : Nat) (curHyps : List HolTerm) (th : Thm) : Except String Thm :=
  let proveGuard (p : HolTerm) : Except String Thm :=
    match Thm.arithDecide curHyps p with
    | .ok h => .ok h
    | .error err => do
      let (q, eq) <- reduceArrayWithProof 32 curHyps p
      if alphaEq 1024 p q then throw err
      Thm.eqMp (<- Thm.sym eq) (<- Thm.arithDecide curHyps q)
  match fuel with
  | 0 => .ok th
  | fuel' + 1 =>
    match th.concl with
    | .imp p _ => do
      let thP <-
        match curHyps.find? (fun h => alphaEq 1024 h p) with
        | some h => Thm.assume h
        | none =>
          match p with
          | .eq l r => if alphaEq 1024 l r then Thm.refl l else proveGuard p
          | _ => proveGuard p
      let thNext <- Thm.mp th thP
      dischargeImpGuards fuel' curHyps thNext
    | _ => .ok th

/-- Collect all subterms of `t` (bounded, deduplicated by `alphaEq`). -/
def collectSubterms (fuel : Nat) (t : HolTerm) (acc : List HolTerm) : List HolTerm :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    let acc1 := if acc.any (fun x => alphaEq 256 x t) then acc else t :: acc
    if acc1.length >= 96 then acc1
    else
      match t with
      | .app f a | .eq f a | .and f a | .or f a | .imp f a
      | .add f a | .sub f a | .mul f a | .ediv f a | .emod f a
      | .lt f a | .le f a =>
        collectSubterms fuel' a (collectSubterms fuel' f acc1)
      | .not a | .neg a => collectSubterms fuel' a acc1
      | .ite c a b => collectSubterms fuel' b (collectSubterms fuel' a (collectSubterms fuel' c acc1))
      | .ctorApp _ _ args _ => args.foldl (fun st x => collectSubterms fuel' x st) acc1
      | .matchCtor s _ _ _ => collectSubterms fuel' s acc1
      | _ => acc1

/-- Collect all `Array`-typed subterms `(elemTy, arrTerm)` from a list of terms. -/
private def collectArraySubterms (terms : List HolTerm) : List (HolTy × HolTerm) :=
  let subs := terms.foldl (fun acc t => collectSubterms 32 t acc) []
  subs.filterMap fun s =>
    match holTermTy? 256 s with
    | some (.array ety) => some (ety, s)
    | _ => none

/-- Derive LCF theorems `⊢ c = True` from `Γ ⊢ c` and `⊢ c = False` from `Γ ⊢ ~c` using `Thm.propExt`. -/
private def thmToEqTrue (thC : Thm) : Except String Thm := do
  let c := thC.concl
  let thFwd <- Thm.impIntro c Thm.truthIntro
  let thBwd <- Thm.impIntro (.boolLit true) thC
  Thm.propExt thFwd thBwd

private def thmNotToEqFalse (c : HolTerm) (thNotC : Thm) : Except String Thm := do
  let thContr <- Thm.arithDecide [c, .not c] (.boolLit false)
  let thContr' <- cutThm thNotC thContr
  let thFwd <- Thm.impIntro c thContr'
  let thFalse <- Thm.assume (.boolLit false)
  let thEx <- Thm.exFalso thFalse c
  let thBwd <- Thm.impIntro (.boolLit false) thEx
  Thm.propExt thFwd thBwd

/-- Type arguments that make the types inside `pat` match those in the same places of `t`. -/
def matchTermTypes (fuel : Nat) (env : List (String × HolTy)) (pat t : HolTerm) : Option (List (String × HolTy)) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match pat with
    | .var _ pty =>
      match holTermTy? 256 t with
      | some ty => matchHolTy 64 env pty ty
      | none => none
    | .const n pty => match t with | .const m ty => if n == m then matchHolTy 64 env pty ty else none | _ => none
    | .app f a =>
      match t with
      | .app g b => (matchTermTypes fuel' env f g).bind (fun e => matchTermTypes fuel' e a b)
      | _ => none
    | .not p => match t with
      | .not q => matchTermTypes fuel' env p q
      | _ => none
    | .eq x y => match t with
      | .eq a b => (matchTermTypes fuel' env x a).bind (fun e => matchTermTypes fuel' e y b)
      | _ => none
    | .add x y => match t with
      | .add a b => (matchTermTypes fuel' env x a).bind (fun e => matchTermTypes fuel' e y b)
      | _ => none
    | .sub x y => match t with
      | .sub a b => (matchTermTypes fuel' env x a).bind (fun e => matchTermTypes fuel' e y b)
      | _ => none
    | _ =>
      match holTermTy? 256 pat, holTermTy? 256 t with
      | some pty, some ty => matchHolTy 64 env pty ty
      | _, _ => none

/-- `th` at the types of `t`, if `th` is a closed theorem whose left (or, with `allowSym`, right) side is
    a more general form of `t`. -/
def specializeThmTypes (allowSym : Bool) (th : Thm) (t : HolTerm) : Thm :=
  if !th.hyps.isEmpty || termTyVarsWithin [] 1024 th.concl then th
  else
    let (_, body0) := peelForalls 16 th.concl
    let (_, head0) := peelImps 16 body0
    match head0 with
    | .eq l r =>
      let env? :=
        match matchTermTypes 64 [] l t with
        | some e => some e
        | none => if allowSym then matchTermTypes 64 [] r t else none
      match env? with
      | none | some [] => th
      | some env =>
        match Thm.typeInst env th with
        | .ok th' => th'
        | .error _ => th
    | _ => th

/-- Rewrite `t` bottom-up using a list of proved theorems (which may be `∀`-quantified and/or
    implication-guarded equalities). Produces `(t', Thm : Γ ⊢ t = t')`. -/
def rewriteTermWithThms (fuel : Nat) (curHyps : List HolTerm) (rwThms : List Thm)
    (allowSym : Bool) (t : HolTerm) : Except String (HolTerm × Thm) :=
  let tryOneHere (cur : HolTerm) : Except String (Option (HolTerm × Thm)) :=
    rwThms.foldlM (fun found? th0 =>
      match found? with
      | some _ => .ok found?
      | none =>
        let th := specializeThmTypes allowSym th0 cur
        let (binders, body0) := peelForalls 16 th.concl
        let (_, head0) := peelImps 16 body0
        let tryOrient (lhs rhs : HolTerm) (flip : Bool) : Option (HolTerm × Thm) :=
          -- Avoid bare-variable LHS rewriting (prevents infinite rewrite loops)
          match lhs with
          | .var _ _ =>
            if binders.isEmpty then
              -- Concrete hypothesis `x = e`: allow if `x` does not occur in `e`
              match freeVarNamesChecked 256 rhs with
              | .ok rfvs =>
                match lhs with
                | .var vn _ =>
                  if rfvs.contains vn then none
                  else if alphaEq 256 cur lhs then
                    match (if flip then Thm.sym th else .ok th) with
                    | .ok thEq => some (rhs, thEq)
                    | .error _ => none
                  else none
                | _ => none
              | .error _ => none
            else none
          | _ =>
            if alphaEq 256 lhs rhs then none
            else
              match matchHolTerm 64 binders lhs cur [] with
              | none => none
              | some env =>
                if env.length != binders.length then none
                else
                  let mkEqThm : Except String Thm := do
                    let thInst <- instForallThm th binders env
                    let thUnguarded <- dischargeImpGuards 16 curHyps thInst
                    if flip then Thm.sym thUnguarded else .ok thUnguarded
                  match mkEqThm with
                  | .ok thEq =>
                    match thEq.concl with
                    | .eq l' r' =>
                      if alphaEq 256 l' cur && !alphaEq 256 l' r' then some (r', thEq)
                      else none
                    | _ => none
                  | .error _ => none
        match head0 with
        | .eq lhs rhs =>
          match tryOrient lhs rhs false with
          | some res => .ok (some res)
          | none =>
            if allowSym then .ok (tryOrient rhs lhs true) else .ok none
        | _ => .ok none) none
  match fuel with
  | 0 => do let th <- Thm.refl t; return (t, th)
  | fuel' + 1 => do
    let rwBin (l r : HolTerm) (mk : HolTerm -> HolTerm -> HolTerm) : Except String (HolTerm × Thm) := do
      let (l', thL) <- rewriteTermWithThms fuel' curHyps rwThms allowSym l
      let t1 := mk l' r
      let th1 <- Thm.rewriteTerm thL t t1
      let (r', thR) <- rewriteTermWithThms fuel' curHyps rwThms allowSym r
      let t2 := mk l' r'
      let th2 <- Thm.rewriteTerm thR t1 t2
      let thAll <- Thm.trans th1 th2
      return (t2, thAll)
    let rwUn (a : HolTerm) (mk : HolTerm -> HolTerm) : Except String (HolTerm × Thm) := do
      let (a', thA) <- rewriteTermWithThms fuel' curHyps rwThms allowSym a
      let t1 := mk a'
      let th1 <- Thm.rewriteTerm thA t t1
      return (t1, th1)
    let (tSub, thSub) <-
      match t with
      | .app f a => rwBin f a HolTerm.app
      | .eq l r => rwBin l r HolTerm.eq
      | .and l r => rwBin l r HolTerm.and
      | .or l r => rwBin l r HolTerm.or
      | .imp l r => rwBin l r HolTerm.imp
      | .add l r => rwBin l r HolTerm.add
      | .sub l r => rwBin l r HolTerm.sub
      | .mul l r => rwBin l r HolTerm.mul
      | .ediv l r => rwBin l r HolTerm.ediv
      | .emod l r => rwBin l r HolTerm.emod
      | .lt l r => rwBin l r HolTerm.lt
      | .le l r => rwBin l r HolTerm.le
      | .not a => rwUn a HolTerm.not
      | .neg a => rwUn a HolTerm.neg
      | .ite c a b => do
        let (c', thC) <- rewriteTermWithThms fuel' curHyps rwThms allowSym c
        let t1 := HolTerm.ite c' a b
        let th1 <- Thm.rewriteTerm thC t t1
        let (a', thA) <- rewriteTermWithThms fuel' curHyps rwThms allowSym a
        let t2 := HolTerm.ite c' a' b
        let th2 <- Thm.rewriteTerm thA t1 t2
        let (b', thB) <- rewriteTermWithThms fuel' curHyps rwThms allowSym b
        let t3 := HolTerm.ite c' a' b'
        let th3 <- Thm.rewriteTerm thB t2 t3
        let th12 <- Thm.trans th1 th2
        let thAll <- Thm.trans th12 th3
        pure (t3, thAll)
      | .matchCtor s adt arms ty => do
        let (s', thS) <- rewriteTermWithThms fuel' curHyps rwThms allowSym s
        let t1 := HolTerm.matchCtor s' adt arms ty
        let th1 <- Thm.rewriteTerm thS t t1
        pure (t1, th1)
      | .ctorApp adt cn cargs ty => do
        let th0 <- Thm.refl t
        let (finT, finTh, _) <-
          (List.range cargs.length).foldlM
            (fun (acc : HolTerm × Thm × List HolTerm) idx =>
              let (curT, curTh, curArgs) := acc
              match curArgs[idx]? with
              | none => pure acc
              | some a => do
                let (a', thA) <- rewriteTermWithThms fuel' curHyps rwThms allowSym a
                let nextArgs := curArgs.set idx a'
                let nextT := HolTerm.ctorApp adt cn nextArgs ty
                let thStep <- Thm.rewriteTerm thA curT nextT
                let thComb <- Thm.trans curTh thStep
                pure (nextT, thComb, nextArgs))
            (t, th0, cargs)
        pure (finT, finTh)
      | _ => do let th <- Thm.refl t; pure (t, th)
    match <- tryOneHere tSub with
    | some (tNext, thHere) =>
      let thAll <- Thm.trans thSub thHere
      return (tNext, thAll)
    | none => return (tSub, thSub)

/-- Collapse any `ite c a b` whose condition `c` or `~c` is directly provable from `curHyps`
    via `Thm.arithDecide` + `Thm.propExt` + `Thm.iteTrue`/`Thm.iteFalse`. -/
def reduceDecidableIteWithProof (fuel : Nat) (curHyps : List HolTerm) (t : HolTerm) :
    Except String (HolTerm × Thm) :=
  match fuel with
  | 0 => do let th <- Thm.refl t; return (t, th)
  | fuel' + 1 => do
    let redBin (l r : HolTerm) (mk : HolTerm -> HolTerm -> HolTerm) : Except String (HolTerm × Thm) := do
      let (l', thL) <- reduceDecidableIteWithProof fuel' curHyps l
      let t1 := mk l' r
      let th1 <- Thm.rewriteTerm thL t t1
      let (r', thR) <- reduceDecidableIteWithProof fuel' curHyps r
      let t2 := mk l' r'
      let th2 <- Thm.rewriteTerm thR t1 t2
      let thAll <- Thm.trans th1 th2
      return (t2, thAll)
    let redUn (a : HolTerm) (mk : HolTerm -> HolTerm) : Except String (HolTerm × Thm) := do
      let (a', thA) <- reduceDecidableIteWithProof fuel' curHyps a
      let t1 := mk a'
      let th1 <- Thm.rewriteTerm thA t t1
      return (t1, th1)
    match t with
    | .ite c a b =>
      let tryC : Except String (Option (HolTerm × Thm)) :=
        match Thm.arithDecide curHyps c with
        | .ok thC => do
          let thEqT <- thmToEqTrue thC
          let t1 := HolTerm.ite (.boolLit true) a b
          let th1 <- Thm.rewriteTerm thEqT t t1
          let th2 <- Thm.iteTrue a b
          let th12 <- Thm.trans th1 th2
          let (a', thA) <- reduceDecidableIteWithProof fuel' curHyps a
          let thAll <- Thm.trans th12 thA
          .ok (some (a', thAll))
        | .error _ =>
          match Thm.arithDecide curHyps (.not c) with
          | .ok thNC => do
            let thEqF <- thmNotToEqFalse c thNC
            let t1 := HolTerm.ite (.boolLit false) a b
            let th1 <- Thm.rewriteTerm thEqF t t1
            let th2 <- Thm.iteFalse a b
            let th12 <- Thm.trans th1 th2
            let (b', thB) <- reduceDecidableIteWithProof fuel' curHyps b
            let thAll <- Thm.trans th12 thB
            .ok (some (b', thAll))
          | .error _ => .ok none
      match <- tryC with
      | some res => return res
      | none => do
        let (c', thC) <- reduceDecidableIteWithProof fuel' curHyps c
        let t1 := HolTerm.ite c' a b
        let th1 <- Thm.rewriteTerm thC t t1
        let (a', thA) <- reduceDecidableIteWithProof fuel' curHyps a
        let t2 := HolTerm.ite c' a' b
        let th2 <- Thm.rewriteTerm thA t1 t2
        let (b', thB) <- reduceDecidableIteWithProof fuel' curHyps b
        let t3 := HolTerm.ite c' a' b'
        let th3 <- Thm.rewriteTerm thB t2 t3
        let th12 <- Thm.trans th1 th2
        let thAll <- Thm.trans th12 th3
        return (t3, thAll)
    | .app f a => redBin f a HolTerm.app
    | .eq l r => redBin l r HolTerm.eq
    | .and l r => redBin l r HolTerm.and
    | .or l r => redBin l r HolTerm.or
    | .imp l r => redBin l r HolTerm.imp
    | .add l r => redBin l r HolTerm.add
    | .sub l r => redBin l r HolTerm.sub
    | .mul l r => redBin l r HolTerm.mul
    | .ediv l r => redBin l r HolTerm.ediv
    | .emod l r => redBin l r HolTerm.emod
    | .lt l r => redBin l r HolTerm.lt
    | .le l r => redBin l r HolTerm.le
    | .not a => redUn a HolTerm.not
    | .neg a => redUn a HolTerm.neg
    | .matchCtor s adt arms ty => do
      let (s', thS) <- reduceDecidableIteWithProof fuel' curHyps s
      let t1 := HolTerm.matchCtor s' adt arms ty
      let th1 <- Thm.rewriteTerm thS t t1
      return (t1, th1)
    | .ctorApp adt cn cargs ty => do
      let th0 <- Thm.refl t
      let (finT, finTh, _) <-
        (List.range cargs.length).foldlM
          (fun (acc : HolTerm × Thm × List HolTerm) idx =>
            let (curT, curTh, curArgs) := acc
            match curArgs[idx]? with
            | none => pure acc
            | some a => do
              let (a', thA) <- reduceDecidableIteWithProof fuel' curHyps a
              let nextArgs := curArgs.set idx a'
              let nextT := HolTerm.ctorApp adt cn nextArgs ty
              let thStep <- Thm.rewriteTerm thA curT nextT
              let thComb <- Thm.trans curTh thStep
              pure (nextT, thComb, nextArgs))
          (t, th0, cargs)
      return (finT, finTh)
    | _ => do let th <- Thm.refl t; return (t, th)

/-- `⊢ toInt a = toInt b -> a = b` for a fixed-width integer type. -/
def fixedEqOfValues (f : HolFixedInt) (ty : HolTy) (a b : HolTerm) : Except String Thm := do
  let sameValue := HolTerm.eq (.fixedToInt f ty a) (.fixedToInt f ty b)
  let thOfInt <- Thm.rewriteTerm (<- Thm.assume sameValue) (.fixedOfInt f ty (.fixedToInt f ty a)) (.fixedOfInt f ty (.fixedToInt f ty b))
  let thA <- Thm.sym (<- Thm.fixedOfIntToInt ty a)
  Thm.impIntro sameValue (<- Thm.trans (<- Thm.trans thA thOfInt) (<- Thm.fixedOfIntToInt ty b))

/-- Prove `a = b` for fixed-width integers from their values. -/
def proveFixedEq (hyps : List HolTerm) (a b : HolTerm) : Except String Thm := do
  let some ty := holTermTy? 1024 a | .error "not a fixed-width integer"
  let some f := holFixedInt? ty | .error "not a fixed-width integer"
  let sameValue := HolTerm.eq (.fixedToInt f ty a) (.fixedToInt f ty b)
  let (reduced, thReduce) <- reduceArrayWithProof 32 hyps sameValue
  let thValues <- Thm.eqMp (<- Thm.sym thReduce) (<- Thm.arithDecide hyps reduced)
  dischargeExtraHyps hyps (<- Thm.mp (<- fixedEqOfValues f ty a b) thValues)

/-- What an equation or disequation between fixed-width integers says about their values, for `arith`. -/
private def fixedValueFact (th : Thm) : Except String Thm := do
  let (a, b, equal) <-
    match th.concl with
    | .eq a b => .ok (a, b, true)
    | .not (.eq a b) => .ok (a, b, false)
    | _ => .error "not an equation"
  let some ty := holTermTy? 1024 a | .error "not a fixed-width integer"
  let some f := holFixedInt? ty | .error "not a fixed-width integer"
  let valA := HolTerm.fixedToInt f ty a
  let fact ←
    if equal then
      let thEq <- Thm.rewriteTerm th (.eq valA valA) (.eq valA (.fixedToInt f ty b))
      Thm.eqMp thEq (<- Thm.refl valA)
    else
      let thImp <- fixedEqOfValues f ty a b
      let differ := HolTerm.not (.eq valA (.fixedToInt f ty b))
      let th1 <- Thm.impIntro thImp.concl (<- Thm.arithDecide [thImp.concl, th.concl] differ)
      Thm.mp (<- Thm.impIntro th.concl (<- Thm.mp th1 thImp)) th
  -- Keep byte equality itself for string and bit proofs. Arithmetic also needs
  -- the derived `Byte.toInt x ≠ 255`, not `Byte.toInt x ≠ Byte.toInt 255u8`.
  if (a matches .app _ (.intLit _)) || (b matches .app _ (.intLit _)) then
    let (_, eq) ← reduceArrayWithProof 4 [] fact.concl
    Thm.eqMp eq fact
  else return fact

/-- Find the first `ite` condition occurring inside `t` (for automatic `Thm.byCases` splitting). -/
def findFirstIteCond (fuel : Nat) (t : HolTerm) : Option HolTerm :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match t with
    | .ite c _ _ => some c
    | .app f a | .eq f a | .and f a | .or f a | .imp f a
    | .add f a | .sub f a | .mul f a | .ediv f a | .emod f a
    | .lt f a | .le f a =>
      (findFirstIteCond fuel' f).orElse fun _ => findFirstIteCond fuel' a
    | .not a | .neg a => findFirstIteCond fuel' a
    | .ctorApp _ _ args _ => args.findSome? (findFirstIteCond fuel')
    | .matchCtor s _ _ _ => findFirstIteCond fuel' s
    | _ => none

/-- A conditional tested against a known constructor is a useful case split:
    each branch immediately yields field equalities or a contradiction. -/
private def ctorGuard? : HolTerm -> Option HolTerm
  | .eq (.ite c _ _) (.ctorApp ..) | .eq (.ctorApp ..) (.ite c _ _) => some c
  | _ => none

/-- Unpack conjunctions, `Array.length >= 0`, constructor injectivity, constructor distinctness,
    and bounded quantifier/implication instantiations from `curHyps` and `extraThms`.
    Every returned theorem has ALL hypotheses in `curHyps` (or earlier returned theorems)! -/
private def deriveContextThms (thy : HolTheory) (curHyps : List HolTerm) (extraThms : List Thm)
    (curGoal : HolTerm) (fnNames : List String := []) : List Thm :=
  let hasFact (facts : List Thm) (p : HolTerm) : Bool :=
    curHyps.any (fun h => alphaEq 256 h p) || facts.any (fun th => alphaEq 256 th.concl p)
  let addFact (facts : List Thm) (th : Thm) : List Thm :=
    if facts.length >= 64 || hasFact facts th.concl then facts else facts ++ [th]
  -- 0. Unfold requested definitions `fnNames` inside hypotheses via LCF `unfoldTermWithProof` + `reduceTermWithProof`
  let f0 :=
    if fnNames.isEmpty then []
    else
      curHyps.foldl (fun acc h =>
        match Thm.assume h with
        | .error _ => acc
        | .ok thH =>
          let step : Except String Thm := do
            let (h1, thU1) <- unfoldTermWithProof 32 thy fnNames h
            let (h2, thR1) <- reduceTermWithProof 32 thy h1
            let th12 <- Thm.trans thU1 thR1
            let (hFin, thEq) <-
              match (do
                let (h3, thU2) <- unfoldTermWithProof 32 thy fnNames h2
                let (h4, thR2) <- reduceTermWithProof 32 thy h3
                let th34 <- Thm.trans thU2 thR2
                let thAll <- Thm.trans th12 th34
                let thAllDisc <- dischargeExtraHyps curHyps thAll
                .ok (h4, thAllDisc)) with
              | .ok res => .ok res
              | .error _ => do
                let th12Disc <- dischargeExtraHyps curHyps th12
                .ok (h2, th12Disc)
            if alphaEq 1024 hFin h then .error "unchanged"
            else do
              let thRes <- Thm.eqMp thEq thH
              if thRes.hyps.all (fun hyp => curHyps.any (fun ch => alphaEq 1024 ch hyp)) then
                .ok thRes
              else
                .error "undischarged hypothesis"
          match step with
          | .ok thUnf => addFact acc thUnf
          | .error _ => acc) []
  -- 1. Unpack `/\` hypotheses (both original and unfolded) via `Thm.conjLeft` / `Thm.conjRight`
  let rec unpackConj (fuel : Nat) (th : Thm) (acc : List Thm) : List Thm :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      match th.concl with
      | .and _ _ =>
        let acc1 :=
          match Thm.conjLeft th with
          | .ok thL => unpackConj fuel' thL (addFact acc thL)
          | .error _ => acc
        match Thm.conjRight th with
        | .ok thR => unpackConj fuel' thR (addFact acc1 thR)
        | .error _ => acc1
      | _ => acc
  let f1a :=
    curHyps.foldl (fun acc h =>
      match Thm.assume h with
      | .ok thH => unpackConj 12 thH acc
      | .error _ => acc) f0
  let f1 := f0.foldl (fun acc th => unpackConj 12 th acc) f1a
  -- 2. Add `0 <= Array.length a` for every `Array`-typed subterm via `Thm.arrLenNonneg`
  let arrTerms := collectArraySubterms (curGoal :: curHyps ++ f1.map (·.concl))
  let f2 :=
    arrTerms.foldl (fun acc (ety, a) =>
      match Thm.arrLenNonneg ety a with
      | .ok th => addFact acc th
      | .error _ => acc) f1
  -- 3. Add `Thm.ctorInjective` & `Thm.ctorDistinct` consequences for constructor equalities
  let allHypThms : List Thm :=
    curHyps.filterMap (fun h => (Thm.assume h).toOption) ++ f2
  let f3 :=
    allHypThms.foldl (fun acc th =>
      -- After splitting a constructor guard, reduce the *hypothesis*, not
      -- just the goal. Keep a derivation from the original branch assumptions.
      let (acc, th) := if (ctorGuard? th.concl).isSome then
          match reduceDecidableIteWithProof 32 curHyps th.concl >>= fun (_, eq) => Thm.eqMp eq th with
          | .ok reduced => (addFact acc reduced, reduced)
          | .error _ => (acc, th)
        else (acc, th)
      match th.concl with
      | .eq t1@(.ctorApp adt1 c1 args1 _) t2@(.ctorApp adt2 c2 args2 _) =>
        if adt1 == adt2 && c1 == c2 && args1.length == args2.length then
          (List.range args1.length).foldl (fun accI idx =>
            match Thm.ctorInjective thy th idx with
            | .ok thInj => addFact accI thInj
            | .error _ => accI) acc
        else if adt1 == adt2 && c1 != c2 then
          match Thm.ctorDistinct thy t1 t2 with
          | .ok thDist => addFact acc thDist
          | .error _ => acc
        else acc
      | _ =>
        match fixedValueFact th with
        | .ok thValue => addFact acc thValue
        | .error _ => acc) f2
  -- 4. Bounded E-matching / instantiation of `∀`-quantified hypotheses & `extraThms`
  let allHypsNow := curHyps ++ f3.map (·.concl)
  let candSubterms := (curGoal :: allHypsNow).foldl (fun acc t => collectSubterms 24 t acc) []
  let quantSources : List Thm :=
    (allHypThms ++ extraThms).filter fun th =>
      match th.concl with | .forall _ _ _ | .imp _ _ => true | _ => false
  let f4 :=
    quantSources.foldl (fun acc th =>
      let hypsSnap := curHyps ++ acc.map (·.concl)
      let (binders, body) := peelForalls 8 th.concl
      let (guards, head) := peelImps 8 body
      if binders.isEmpty then
        match dischargeImpGuards 8 hypsSnap th with
        | .ok thD => addFact acc thD
        | .error _ => acc
      else
        -- Try matching head (or LHS of equality head, or each guard) against candidate subterms
        let tryMatchAgainst (pat : HolTerm) (curAcc : List Thm) : List Thm :=
          candSubterms.foldl (fun aInner sub =>
            if aInner.length >= 64 then aInner
            else
              match matchHolTerm 32 binders pat sub [] with
              | some env =>
                if env.length == binders.length then
                  match instForallThm th binders env >>= dischargeImpGuards 8 (curHyps ++ aInner.map (·.concl)) with
                  | .ok thInst => addFact aInner thInst
                  | .error _ => aInner
                else aInner
              | none => aInner) curAcc
        let acc1 := tryMatchAgainst head acc
        let acc2 :=
          match head with
          | .eq lhs _ => tryMatchAgainst lhs acc1
          | _ => acc1
        -- Also for single-variable `∀ k : Int. ...` (like strong induction IH!), try concrete `Int` subterms
        let acc3 :=
          match binders with
          | [(_, .int)] =>
            let intCands := candSubterms.filter (fun s => holTermTy? 128 s == some .int)
            intCands.foldl (fun aInner cand =>
              if aInner.length >= 64 then aInner
              else
                match Thm.forallElim cand th >>= dischargeImpGuards 8 (curHyps ++ aInner.map (·.concl)) with
                | .ok thInst => addFact aInner thInst
                | .error _ => aInner) acc2
          | _ => acc2
        let _ := guards
        acc3) f3
  f4

/-- Rewrite the active goal using `rwThms` + equality hypotheses in `hyps`, returning `(goal', hyps ⊢ goal = goal')`.
    Used by both the Isar `rewrite [...]` step and `tacticRewrite`. -/
def rewriteGoalStep (thy : HolTheory) (rwThms : List Thm) (hyps : List HolTerm) (goal : HolTerm) :
    Except String (HolTerm × Thm) := do
  let hypEqThms : List Thm :=
    hyps.filterMap fun h =>
      match h with | .eq _ _ => (Thm.assume h).toOption | _ => none
  let allRw := rwThms ++ hypEqThms
  let (g1, th1) <- rewriteTermWithThms 32 hyps allRw false goal
  let (g2, th2) <-
    if alphaEq 1024 g1 goal then rewriteTermWithThms 32 hyps rwThms true goal
    else .ok (g1, th1)
  let (g3, th3) <- reduceTermWithProof 32 thy g2
  let (g4, th4) <- reduceArrayWithProof 32 hyps g3
  let th12 <- Thm.trans th2 th3
  let thAll <- Thm.trans th12 th4
  return (g4, thAll)

/-- Derived LCF `rewrite` tactic: rewrites with `rwThms` + equality hypotheses, reduces, and closes. -/
def tacticRewrite (thy : HolTheory) (rwThms : List Thm) (hyps : List HolTerm) (goal : HolTerm) :
    Except String Thm := do
  let (g', thEq) <- rewriteGoalStep thy rwThms hyps goal
  let thBack <- Thm.sym thEq
  let thG' <-
    match g' with
    | .boolLit true => .ok Thm.truthIntro
    | .eq l r =>
      if alphaEq 1024 l r then Thm.refl l else Thm.arithDecide hyps g'
    | _ =>
      match hyps.find? (fun h => alphaEq 1024 h g') with
      | some h => Thm.assume h
      | none => Thm.arithDecide hyps g'
  let thRaw <- Thm.eqMp thBack thG'
  dischargeExtraHyps hyps thRaw

/-- Derived LCF `simp` tactic supporting both function definitions (`fnNames`) and proved
    equality lemmas (`extraThms`), plus automatic `Array` axiom reduction. -/
def tacticSimpWithThms (thy : HolTheory) (fnNames : List String) (extraThms : List Thm)
    (hyps : List HolTerm) (goal : HolTerm) : Except String Thm := do
  let rec solve (fuel : Nat) (curHyps : List HolTerm) (curGoal : HolTerm) : Except String Thm :=
    match fuel with
    | 0 => .error "tacticSimp fuel exhausted"
    | fuel' + 1 =>
      match curGoal with
      | .forall v vty body => do
        let hypFvs <- curHyps.foldlM (fun acc h => do .ok (acc ++ (<- freeVarNamesChecked 1024 h))) []
        let (v', body') <-
          if hypFvs.contains v then do
            let bfvs <- freeVarNamesChecked 1024 body
            let fresh := freshAvoid v (hypFvs ++ bfvs)
            let b' <- substTermChecked 1024 v (.var fresh vty) body
            .ok (fresh, b')
          else .ok (v, body)
        let thBody <- solve fuel' curHyps body'
        Thm.forallIntro v' vty thBody
      | .imp p q => do
        let thQ <- solve fuel' (curHyps ++ [p]) q
        Thm.impIntro p thQ
      | _ => do
        let derived := deriveContextThms thy curHyps extraThms curGoal fnNames
        let extHyps := curHyps ++ derived.map (·.concl)
        let hypEqThms : List Thm :=
          extHyps.filterMap fun h =>
            match h with | .eq _ _ => (Thm.assume h).toOption | _ => none
        let rwPool := extraThms ++ hypEqThms
        let tryCloseTerm (cand : HolTerm) : Option Thm :=
          let r : Except String Thm :=
            match cand with
            | .boolLit true => .ok Thm.truthIntro
            | .eq l r =>
              if alphaEq 1024 l r then Thm.refl l
              else (Thm.arithDecide extHyps cand).orElseLazy fun _ => proveFixedEq extHyps l r
            | _ =>
              match extHyps.find? (fun h => alphaEq 1024 h cand) with
              | some h => Thm.assume h
              | none => Thm.arithDecide extHyps cand
          r.toOption
        let rec simpRounds (rounds : Nat) (cur : HolTerm) (thAcc : Thm) : Except String (HolTerm × Thm) :=
          match rounds with
          | 0 => .ok (cur, thAcc)
          | r' + 1 => do
            let (u1, thU) <- unfoldTermWithProof 32 thy fnNames cur
            let (u2, thR) <- reduceTermWithProof 32 thy u1
            let (u3, thA) <- reduceArrayWithProof 32 extHyps u2
            let (u4, thI) <- reduceDecidableIteWithProof 32 extHyps u3
            let (u5, thW) <- rewriteTermWithThms 32 extHyps rwPool false u4
            let (u6, thR2) <- reduceTermWithProof 32 thy u5
            let th1 <- Thm.trans thU thR
            let th2 <- Thm.trans th1 thA
            let th3 <- Thm.trans th2 thI
            let th4 <- Thm.trans th3 thW
            let th5 <- Thm.trans th4 thR2
            let thNext <- Thm.trans thAcc th5
            if alphaEq 1024 u6 cur || (tryCloseTerm u6).isSome then .ok (u6, thNext)
            else simpRounds r' u6 thNext
        let thInit <- Thm.refl curGoal
        let (gFin, thFwd) <- simpRounds (if fnNames.isEmpty && extraThms.isEmpty then 3 else 6) curGoal thInit
        let thBack <- Thm.sym thFwd
        let thGFin <-
          match gFin with
          | .boolLit true => .ok Thm.truthIntro
          | .eq l r =>
            if alphaEq 1024 l r then Thm.refl l
            else
              match Thm.arithDecide curHyps gFin with
              | .ok th => .ok th
              | .error _ =>
                match proveFixedEq extHyps l r with
                | .ok th => .ok th
                | .error _ => Thm.arithDecide extHyps gFin
          | _ =>
            match extHyps.find? (fun h => alphaEq 1024 h gFin) with
            | some h => Thm.assume h
            | none =>
              match Thm.arithDecide curHyps gFin with
              | .ok th => .ok th
              | .error _ => Thm.arithDecide extHyps gFin
        let thRaw <- Thm.eqMp thBack thGFin
        let thDisc <- dischargeExtraHyps extHyps thRaw
        cutDerivedThms derived thDisc
  solve 64 hyps goal

/-- Backwards-compatible `tacticSimp` delegating to `tacticSimpWithThms`. -/
def tacticSimp (thy : HolTheory) (fnNames : List String) (hyps : List HolTerm) (goal : HolTerm) :
    Except String Thm :=
  tacticSimpWithThms thy fnNames [] hyps goal

/-- Derived LCF `auto` tactic supporting both defs and proved theorems. -/
def tacticAutoWithThms (thy : HolTheory) (fnNames : List String) (extraThms : List Thm)
    (hyps : List HolTerm) (goal : HolTerm) : Except String Thm :=
  match tacticSimpWithThms thy fnNames extraThms hyps goal with
  | .ok th => .ok th
  | .error err1 =>
    let rec splitSolve (fuel : Nat) (curHyps : List HolTerm) (curGoal : HolTerm) : Except String Thm :=
      match fuel with
      | 0 => .error err1
      | fuel' + 1 =>
        match curGoal with
        | .forall v vty body => do
          let hypFvs <- curHyps.foldlM (fun acc h => do .ok (acc ++ (<- freeVarNamesChecked 1024 h))) []
          let (v', body') <-
            if hypFvs.contains v then do
              let bfvs <- freeVarNamesChecked 1024 body
              let fresh := freshAvoid v (hypFvs ++ bfvs)
              let b' <- substTermChecked 1024 v (.var fresh vty) body
              .ok (fresh, b')
            else .ok (v, body)
          let thB <- splitSolve fuel' curHyps body'
          Thm.forallIntro v' vty thB
        | .imp p q => do
          let thQ <- splitSolve fuel' (curHyps ++ [p]) q
          Thm.impIntro p thQ
        | .and p q => do
          let thP <- splitSolve fuel' curHyps p
          let thQ <- splitSolve fuel' curHyps q
          Thm.conjIntro thP thQ
        | _ => tacticSimpWithThms thy fnNames extraThms curHyps curGoal
    splitSolve 32 hyps goal

/-- Backwards-compatible `tacticAuto` delegating to `tacticAutoWithThms`. -/
def tacticAuto (thy : HolTheory) (fnNames : List String) (hyps : List HolTerm) (goal : HolTerm) :
    Except String Thm :=
  tacticAutoWithThms thy fnNames [] hyps goal

/-- Reduction can expose an instance of a local equation that was not a
    subterm before unfolding. Try both orientations once, e.g. `h x` back
    to the composed callback it names. No new assumptions or recursive grind. -/
private def closeByLocalEq (thy : HolTheory) (fnNames : List String)
    (hyps : List HolTerm) (goal : HolTerm) : Except String Thm := do
  let eqs := hyps.filterMap fun h =>
    match (peelForalls 8 h).2 with
    | .eq .. => (Thm.assume h).toOption
    | _ => none
  if eqs.isEmpty then throw "no local equations"
  let (g, eq) <- rewriteTermWithThms 32 hyps eqs true goal
  if alphaEq 1024 goal g then throw "no local rewrite"
  let th <- (Thm.arithDecide hyps g).orElseLazy fun _ => tacticSimpWithThms thy fnNames [] hyps g
  Thm.eqMp (<- Thm.sym eq) th

/-- Derived LCF `grind` tactic: peels quantifiers/implications, splits conjunctions, unpacks
    hypotheses + `Array.length >= 0` + `ctorInjective` + `ctorDistinct`, performs bounded
    E-matching instantiation of `∀` hypotheses/lemmas (including strong `Int` IH), simplifies
    via unfold + beta/match + `Array` axioms + decidable `ite` + equality rewriting, automatically
    splits undecided `ite` conditions with `Thm.byCases`, and applies `Thm.funExt` / `Thm.propExt`.
    Every proof step goes through opaque `Thm.*` rules — ZERO new trust! -/
def tacticGrind (thy : HolTheory) (fnNames : List String) (extraThms : List Thm)
    (hyps : List HolTerm) (goal : HolTerm) : Except String Thm :=
  let rec solve (fuel : Nat) (splitBudget : Nat) (curHyps : List HolTerm) (curGoal : HolTerm) :
      Except String Thm :=
    match fuel with
    | 0 => .error s!"grind: proof search budget exhausted on `{curGoal.render}`"
    | fuel' + 1 =>
      match curGoal with
      | .forall v vty body => do
        let hypFvs <- curHyps.foldlM (fun acc h => do .ok (acc ++ (<- freeVarNamesChecked 1024 h))) []
        let (v', body') <-
          if hypFvs.contains v then do
            let bfvs <- freeVarNamesChecked 1024 body
            let fresh := freshAvoid v (hypFvs ++ bfvs)
            let b' <- substTermChecked 1024 v (.var fresh vty) body
            .ok (fresh, b')
          else .ok (v, body)
        let thB <- solve fuel' splitBudget curHyps body'
        Thm.forallIntro v' vty thB
      | .imp p q => do
        let thQ <- solve fuel' splitBudget (curHyps ++ [p]) q
        Thm.impIntro p thQ
      | .and p q => do
        let thP <- solve fuel' splitBudget curHyps p
        let thQ <- solve fuel' splitBudget curHyps q
        Thm.conjIntro thP thQ
      | _ => do
        let derived := deriveContextThms thy curHyps extraThms curGoal fnNames
        let extHyps := curHyps ++ derived.map (·.concl)
        -- Immediate contradiction check (e.g. from `ctorDistinct` or inconsistent linear hyps!)
        match Thm.arithDecide extHyps curGoal with
        | .ok thDirect => cutDerivedThms derived thDirect
        | .error _ => do
          let hypEqThms : List Thm :=
            extHyps.filterMap fun h =>
              match h with | .eq _ _ => (Thm.assume h).toOption | _ => none
          let rwPool := extraThms ++ hypEqThms
          let tryCloseRound (cand : HolTerm) : Bool :=
            let r : Except String Thm :=
              match cand with
              | .boolLit true => .ok Thm.truthIntro
              | .eq l r =>
                if alphaEq 1024 l r then Thm.refl l
                else (Thm.arithDecide extHyps cand).orElseLazy fun _ => proveFixedEq extHyps l r
              | _ =>
                match extHyps.find? (fun h => alphaEq 1024 h cand) with
                | some h => Thm.assume h
                | none => Thm.arithDecide extHyps cand
            r.toOption.isSome
          let rec simpRounds (rounds : Nat) (cur : HolTerm) (thAcc : Thm) : Except String (HolTerm × Thm) :=
            match rounds with
            | 0 => .ok (cur, thAcc)
            | r' + 1 => do
              let (u1, thU) <- unfoldTermWithProof 32 thy fnNames cur
              let (u2, thR) <- reduceTermWithProof 32 thy u1
              let (u3, thA) <- reduceArrayWithProof 32 extHyps u2
              let (u4, thI) <- reduceDecidableIteWithProof 32 extHyps u3
              let (u5, thW) <- rewriteTermWithThms 32 extHyps rwPool false u4
              let (u6, thR2) <- reduceTermWithProof 32 thy u5
              let th1 <- Thm.trans thU thR
              let th2 <- Thm.trans th1 thA
              let th3 <- Thm.trans th2 thI
              let th4 <- Thm.trans th3 thW
              let th5 <- Thm.trans th4 thR2
              let thNext <- Thm.trans thAcc th5
              if alphaEq 1024 u6 cur || tryCloseRound u6 then .ok (u6, thNext)
              else simpRounds r' u6 thNext
          let thInit <- Thm.refl curGoal
          let (gSimp, thFwd) <- simpRounds 6 curGoal thInit
          let thBack <- Thm.sym thFwd
          -- Re-derive facts after simplification (new subterms / array ops may have surfaced!)
          let derived2 := deriveContextThms thy extHyps extraThms gSimp fnNames
          let extHyps2 := extHyps ++ derived2.map (·.concl)
          let finishFromSimp (thG : Thm) : Except String Thm := do
            let thRaw <- Thm.eqMp thBack thG
            let thDisc <- dischargeExtraHyps extHyps2 thRaw
            let thCut2 <- cutDerivedThms derived2 thDisc
            cutDerivedThms derived thCut2
          let directClose : Except String Thm :=
            match gSimp with
            | .boolLit true => .ok Thm.truthIntro
            | .eq l r =>
              if alphaEq 1024 l r then Thm.refl l
              else (proveFixedEq extHyps2 l r).orElseLazy fun _ => Thm.arithDecide extHyps2 gSimp
            | _ =>
              match extHyps2.find? (fun h => alphaEq 1024 h gSimp) with
              | some h => Thm.assume h
              | none => Thm.arithDecide extHyps2 gSimp
          match directClose with
          | .ok thG => finishFromSimp thG
          | .error errClose =>
            if let .ok thG := closeByLocalEq thy fnNames extHyps2 gSimp then
              return <- finishFromSimp thG
            -- If simplification exposed a `forall`/`imp`/`and`, recurse!
            let madeProgress := !alphaEq 1024 gSimp curGoal
            if madeProgress &&
               (match gSimp with | .forall _ _ _ | .imp _ _ | .and _ _ => true | _ => false) then do
              let thG <- solve fuel' splitBudget extHyps2 gSimp
              finishFromSimp thG
            else
              -- Try automatic `byCases` split on an undecided `ite` condition!
              let split? := if splitBudget == 0 then none else
                (findFirstIteCond 32 gSimp).orElse fun _ => extHyps2.findSome? fun h => do
                  let c <- ctorGuard? h
                  guard (!extHyps2.any (fun p => alphaEq 256 p c || alphaEq 256 p (.not c)))
                  return c
              match split? with
              | some cond => do
                let thT <- solve fuel' (splitBudget - 1) (extHyps2 ++ [cond]) gSimp
                let thF <- solve fuel' (splitBudget - 1) (extHyps2 ++ [.not cond]) gSimp
                let thSplit <- Thm.byCases cond thT thF
                finishFromSimp thSplit
              | none =>
                -- Try `funExt` on arrow-typed equality or `propExt` on Bool equality
                match gSimp with
                | .eq f g =>
                  match holTermTy? 256 f, holTermTy? 256 g with
                  | some (.arrow dom _), some (.arrow dom2 _) =>
                    if dom == dom2 && splitBudget > 0 then do
                      let fvs := (gSimp :: extHyps2).foldl (fun a t =>
                        match freeVarNamesChecked 256 t with | .ok vs => a ++ vs | .error _ => a) []
                      let x := freshAvoid "x" fvs
                      let fx := HolTerm.app f (.var x dom)
                      let gx := HolTerm.app g (.var x dom)
                      let thPoint <- solve fuel' (splitBudget - 1) extHyps2 (.forall x dom (.eq fx gx))
                      let thExt <- Thm.funExt thPoint
                      finishFromSimp thExt
                    else .error errClose
                  | some .bool, some .bool =>
                    if splitBudget > 0 then do
                      let thFwdP <- solve fuel' (splitBudget - 1) extHyps2 (.imp f g)
                      let thBwdP <- solve fuel' (splitBudget - 1) extHyps2 (.imp g f)
                      let thExt <- Thm.propExt thFwdP thBwdP
                      finishFromSimp thExt
                    else .error errClose
                  | _, _ => .error errClose
                | _ => .error errClose
  solve 48 6 hyps goal

/-- Derived LCF `blast` tactic: classical first-order natural-deduction / tableau prover layered
    on top of `tacticGrind`. Eliminates `\/` (`Thm.disjElim`) and `∃` (`Thm.existsElim`) hypotheses,
    proves `\/` goals classically via `Thm.byCases` + `disjIntroLeft`/`disjIntroRight`, searches
    candidate witnesses for `∃` goals (`Thm.existsIntro`), and falls back to `tacticGrind`. -/
def tacticBlast (thy : HolTheory) (fnNames : List String) (extraThms : List Thm)
    (hyps : List HolTerm) (goal : HolTerm) : Except String Thm :=
  let rec solve (fuel : Nat) (curHyps : List HolTerm) (curGoal : HolTerm) : Except String Thm :=
    match fuel with
    | 0 => .error s!"blast: proof search depth exceeded on `{curGoal.render}`"
    | fuel' + 1 =>
      -- Fast path: try `tacticGrind` first!
      match tacticGrind thy fnNames extraThms curHyps curGoal with
      | .ok th => .ok th
      | .error errGrind =>
        -- 1. Peel `forall`, `imp`, `and` goals
        match curGoal with
        | .forall v vty body => do
          let hypFvs <- curHyps.foldlM (fun acc h => do .ok (acc ++ (<- freeVarNamesChecked 1024 h))) []
          let (v', body') <-
            if hypFvs.contains v then do
              let bfvs <- freeVarNamesChecked 1024 body
              let fresh := freshAvoid v (hypFvs ++ bfvs)
              let b' <- substTermChecked 1024 v (.var fresh vty) body
              .ok (fresh, b')
            else .ok (v, body)
          let thB <- solve fuel' curHyps body'
          Thm.forallIntro v' vty thB
        | .imp p q => do
          let thQ <- solve fuel' (curHyps ++ [p]) q
          Thm.impIntro p thQ
        | .and p q => do
          let thP <- solve fuel' curHyps p
          let thQ <- solve fuel' curHyps q
          Thm.conjIntro thP thQ
        | _ =>
          -- 2. Eliminate any `\/` hypothesis via `Thm.disjElim`
          match curHyps.find? (fun h => match h with | .or _ _ => true | _ => false) with
          | some hOr@(.or p q) => do
            let restHyps := curHyps.filter (fun x => !alphaEq 1024 x hOr)
            let thOr <- Thm.assume hOr
            let thL <- solve fuel' (restHyps ++ [p]) curGoal
            let thR <- solve fuel' (restHyps ++ [q]) curGoal
            Thm.disjElim thOr thL thR
          | _ =>
            -- 3. Eliminate any `∃` hypothesis via `Thm.existsElim`
            match curHyps.find? (fun h => match h with | .exists _ _ _ => true | _ => false) with
            | some hEx@(.exists origV origTy body) => do
              let restHyps := curHyps.filter (fun x => !alphaEq 1024 x hEx)
              let allFvs <- (curGoal :: curHyps).foldlM (fun acc t =>
                do .ok (acc ++ (<- freeVarNamesChecked 1024 t))) []
              let freshV := freshAvoid origV allFvs
              let instP <- substTermChecked 1024 origV (.var freshV origTy) body
              let thEx <- Thm.assume hEx
              let thBody <- solve fuel' (restHyps ++ [instP]) curGoal
              Thm.existsElim freshV origTy thEx thBody
            | _ =>
              -- 4. Eliminate `P \/ Q` goal via `disjIntroLeft`, `disjIntroRight`, or classical `byCases`
              match curGoal with
              | .or p q =>
                match solve fuel' curHyps p with
                | .ok thP => Thm.disjIntroLeft thP q
                | .error _ =>
                  match solve fuel' curHyps q with
                  | .ok thQ => Thm.disjIntroRight p thQ
                  | .error _ => do
                    let thLeft <- Thm.disjIntroLeft (<- Thm.assume p) q
                    let thQRight <- solve fuel' (curHyps ++ [.not p]) q
                    let thRight <- Thm.disjIntroRight p thQRight
                    Thm.byCases p thLeft thRight
              | .exists v vty body =>
                -- 5. Witness search for `∃ v : T. body` from context subterms + basic constants
                let rawSubs := (curGoal :: curHyps).foldl (fun acc t => collectSubterms 24 t acc) []
                let defaults : List HolTerm :=
                  match vty with
                  | .int => [.intLit 0, .intLit 1, .intLit (-1)]
                  | .bool => [.boolLit true, .boolLit false]
                  | _ => []
                let cands :=
                  (rawSubs.filter (fun s => holTermTy? 128 s == some vty)) ++ defaults
                let tryWitness (w : HolTerm) : Except String Thm := do
                  let inst <- substTermChecked 1024 v w body
                  let thInst <- solve fuel' curHyps inst
                  Thm.existsIntro v vty body w thInst
                match cands.findSome? (fun w => (tryWitness w).toOption) with
                | some thEx => .ok thEx
                | none => .error errGrind
              | .not p =>
                -- Classical negation: assume `p` and derive contradiction -> `~p`
                let tryContra : Except String Thm := do
                  let thFalse <- solve fuel' (curHyps ++ [p]) (.boolLit false)
                  let thLeft <- Thm.exFalso thFalse (.not p)
                  let thRight <- Thm.assume (.not p)
                  Thm.byCases p thLeft thRight
                match tryContra with
                | .ok th => .ok th
                | .error _ => .error errGrind
              | _ => .error errGrind
  solve 24 hyps goal

/-- Format a compact offline tactic call like `grind [foo, bar]` or `arith`. -/
def formatTacticCall (base : String) (premises : List String) : String :=
  if premises.isEmpty then base
  else s!"{base} [{String.intercalate ", " premises}]"

/-- Trusted LCF Sledgehammer reconstruction entry point (`Xylem/Core/HolKernel.lean`).
    Given candidate definitions (`defNames`) and proved theorems (`lemmaThms`) proposed by an
    untrusted external solver, attempts to produce a genuine certified `Thm` via our trusted
    LCF tactics (`arith`, `simp`, `grind`, `blast`). NEVER trusts any external solver claim! -/
def reconstructWithPremises (thy : HolTheory) (defNames : List String)
    (lemmaThms : List (String × Thm)) (hyps : List HolTerm) (goal : HolTerm) :
    Except String (String × Thm) := do
  let verifyThm (tacName : String) (th : Thm) : Except String (String × Thm) := do
    let eqC <- alphaEqChecked 1024 th.concl goal
    if !eqC then
      .error "LCF reconstruction: proved theorem conclusion does not match goal"
    else
      let allHypsOk := th.hyps.all (fun h => hyps.any (fun ch => alphaEq 1024 ch h))
      if !allHypsOk then
        .error "LCF reconstruction: proved theorem depends on extra undischarged hypotheses"
      else
        .ok (tacName, th)
  let allNames := defNames ++ lemmaThms.map Prod.fst
  let thms := lemmaThms.map Prod.snd
  -- 1. Try premise-free `arith` first (shortest possible offline proof!)
  match tacticArith hyps goal with
  | .ok th =>
    match verifyThm "arith" th with
    | .ok res => return res
    | .error _ => pure ()
  | .error _ => pure ()
  -- 2. Try `simp [premises]`
  match tacticSimpWithThms thy defNames thms hyps goal with
  | .ok th =>
    match verifyThm (formatTacticCall "simp" allNames) th with
    | .ok res => return res
    | .error _ => pure ()
  | .error _ => pure ()
  -- 3. Try `grind [premises]`
  match tacticGrind thy defNames thms hyps goal with
  | .ok th =>
    match verifyThm (formatTacticCall "grind" allNames) th with
    | .ok res => return res
    | .error _ => pure ()
  | .error _ => pure ()
  -- 4. Try `blast [premises]`
  match tacticBlast thy defNames thms hyps goal with
  | .ok th => verifyThm (formatTacticCall "blast" allNames) th
  | .error e =>
    .error s!"LCF reconstruction failed (external solver premises could not be certified by HolKernel): {e}"

end Xylem.Core
