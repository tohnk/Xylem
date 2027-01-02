import Xylem.Core.HolExport
import Xylem.Proofs.Core.Eval

namespace Xylem.Proofs.Core.HolEntry
open Xylem.Core

/-!
Record entry facts are about actual inputs, not all the inhabitants of a HOL
record. Reuse the interpreter's value typing, including machine ranges and
finiteness. Layout agreement is a hypothesis about **types**, not an assumption
that the generated formulas hold. Proving lowering supplies that agreement
for every module is separate work.
-/

def logicalTy : Ty → Ty
  | .borrow ty | .box ty => logicalTy ty
  | ty => ty

def unbox : Val → Val
  | .box v => unbox v
  | v => v

theorem unbox_typed {p : CoreProgram} {v : Val} {ty : Ty} (h : ValHasTy p v ty) :
    ∃ w, unbox v = unbox w ∧ ValHasTyCore p w (logicalTy ty) := by
  unfold ValHasTy at h
  induction ty using logicalTy.induct generalizing v with
  | case1 ty ih => exact ih h
  | case2 ty ih =>
    simp only [stripBorrows] at h
    cases h with
    | box w _ h => exact ih (v := w) h
  | case3 ty h₁ h₂ =>
    refine ⟨v, rfl, ?_⟩
    cases ty <;> first | exact h | exact False.elim (h₁ _ rfl) | exact False.elim (h₂ _ rfl)

structure Layout (p : CoreProgram) (adts : List HolAdtDef) where
  related : Ty → HolTy → Prop
  int : ∀ {ty}, related ty .int → ty = .int
  byte : ∀ {ty}, related ty .byte → ty = .byte
  float : ∀ {ty}, related ty .float → ty = .float
  float32 : ∀ {ty}, related ty holFloat32 → ty = .float32
  record : ∀ {ty ht name fields}, related ty ht → entryFields? adts ht = some (name, fields) →
    ∃ mn mrec, ty = .record mn ∧ p.records.find? (·.monoName == mn) = some mrec ∧
      ∀ (i : Nat) ft, fields[i]? = some ft → ∃ t, (mrec.fields.map Prod.snd)[i]? = some t ∧ related (logicalTy t) ft

def read (env : ValEnv) : HolTerm → Option Val
  | .var n _ => (lookupVal n env).map unbox
  | .matchCtor target _ [(_, bs, .var selected _)] _ => do
    let .record _ vs ← read env target | none
    let i ← (bs.map Prod.fst).idxOf? selected
    return unbox (← vs[i]?)
  | _ => none

variable {p : CoreProgram} {adts : List HolAdtDef} {env : ValEnv} {roots : List (String × HolTy)}

def Realizes (L : Layout p adts) (env : ValEnv) (t : HolTerm) (ht : HolTy) : Prop :=
  ∃ ty v, L.related ty ht ∧ ValHasTyCore p v ty ∧ read env t = some (unbox v)

def Inputs (L : Layout p adts) (env : ValEnv) (roots : List (String × HolTy)) : Prop :=
  ∀ n ht, roots.lookup n = some ht →
    ∃ ty v, L.related (logicalTy ty) ht ∧ ValHasTy p v ty ∧ lookupVal n env = some v

theorem entryProjection_sound {L : Layout p adts} (hIn : Inputs L env roots)
    {hint t : HolTerm} {ht : HolTy} (gen : entryProjection? adts roots hint = some (t, ht)) :
    Realizes L env t ht := by
  induction hint using entryProjection?.induct generalizing t ht with
  | case1 n _ =>
    simp only [entryProjection?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at gen
    rcases gen with ⟨ty, h, rfl, rfl⟩
    obtain ⟨r, v, hR, hv, he⟩ := hIn n ty h
    obtain ⟨w, hw, hw'⟩ := unbox_typed hv
    exact ⟨_, w, hR, hw', by simp [read, he, hw]⟩
  | case2 base _ _ bs sel _ _ ih =>
    simp only [entryProjection?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at gen
    rcases gen with ⟨⟨a, ty⟩, hbase, ⟨name, fields⟩, hs, _, hg, i, hi, ft, hf, rfl, rfl⟩
    obtain ⟨rt, v, rel, hv, he⟩ := ih hbase
    obtain ⟨mn, recordInfo, rfl, hm, hfields⟩ := L.record rel hs
    cases hv with
    | record _ m vs find vsTyped =>
      rw [hm] at find
      cases find
      obtain ⟨u, hu, rel'⟩ := hfields i ft hf
      obtain ⟨x, hx, htyped⟩ := listValHasTy_getElem vsTyped hu
      obtain ⟨w, hw, hw'⟩ := unbox_typed htyped
      have len : (bs.map Prod.fst).length ≤ fields.length := by
        simp [guard] at hg
        simp
        omega
      exact ⟨_, w, rel', hw', by simp [read, he, unbox, List.map_fst_zip len, hi, hx, hw]⟩
  | case3 hint h₁ h₂ =>
    rw [entryProjection?] at gen <;> try assumption
    contradiction

/-- A small partial interpretation of HOL. Integers are mathematical, unlike
    the evaluator's checked machine operations. Undefined terms prove nothing. -/
def number (env : ValEnv) : HolTerm → Option Int
  | .intLit n => some n
  | .add a b => do return (← number env a) + (← number env b)
  | .sub a b => do return (← number env a) - (← number env b)
  | .mul a b => do return (← number env a) * (← number env b)
  | .app (.const "Byte.toInt" _) t => do
    let .byte n ← read env t | none
    return n
  | t => do
    let .int n ← read env t | none
    return n

/-- Undefined is distinct from false: in particular `not` must not turn an
    unsupported proposition into a usable path assumption. `and` and `or`
    need only the operands that determine their value. -/
def truth (env : ValEnv) : HolTerm → Option Bool
  | .boolLit b => some b
  | .eq a b => do return (← number env a) == (← number env b)
  | .lt a b => do return (← number env a) < (← number env b)
  | .le a b => do return (← number env a) ≤ (← number env b)
  | .not p => (!·) <$> truth env p
  | .and a b => do if ← truth env a then truth env b else some false
  | .or a b => do if ← truth env a then some true else truth env b
  | .app (.const "Float.isFinite" _) t => do
    let .float f ← read env t | none
    return !f.isNaN && !f.isInf
  | .app (.const "Float32.isFinite" _) t => do
    let .float32 f ← read env t | none
    return !f.isNaN && !f.isInf
  | _ => none

def Holds (env : ValEnv) (t : HolTerm) : Prop := truth env t = some true

theorem holds_and {a b : HolTerm} : Holds env (.and a b) ↔ Holds env a ∧ Holds env b := by
  unfold Holds
  cases h : truth env a with
  | none => simp [truth, h]
  | some v => cases v <;> simp [truth, h]

theorem number_of_read {t : HolTerm} {n : Int} (h : read env t = some (.int n)) : number env t = some n := by
  induction t using number.induct <;> first | (cases h; done) | simp [number, h]


theorem entryFieldFact_sound {L : Layout p adts} {t fact : HolTerm} {ht : HolTy}
    (hv : Realizes L env t ht) (h : entryFieldFact? t ht = some fact) : Holds env fact := by
  obtain ⟨ty, v, rel, hty, he⟩ := hv
  unfold entryFieldFact? at h
  split at h <;> cases h
  · cases L.int rel
    cases hty with
    | int n r =>
      have e := number_of_read (n := n) he
      rw [HolTerm.inI64, holds_and]
      simpa [Holds, truth, e, show number env (.intLit i64Min) = some i64Min from rfl, show number env (.intLit i64Max) = some i64Max from rfl, inI64Range] using r
  · cases L.byte rel
    cases hty with
    | byte n r => rw [HolTerm.inByte, holds_and]; simp [HolTerm.byteToInt, Holds, truth, number, he, unbox] <;> omega
  · cases L.float rel
    cases hty with
    | float f r => simp [HolTerm.isFinite, Holds, truth, he, unbox, r]
  · cases L.float32 rel
    cases hty with
    | float32 f r => simp [HolTerm.isFinite32, Holds, truth, he, unbox, r]

theorem entryFieldHyps_sound {L : Layout p adts} (hIn : Inputs L env roots) (terms : List HolTerm) :
    ∀ fact ∈ entryFieldHyps adts roots terms, Holds env fact := by
  intro fact h
  unfold entryFieldHyps at h
  split at h
  · cases h
  obtain ⟨hint, _, gen⟩ := List.mem_filterMap.mp h
  split at gen
  · simp only [bind, Option.bind_eq_some_iff] at gen
    obtain ⟨⟨t, ht⟩, hT, hF⟩ := gen
    exact entryFieldFact_sound (entryProjection_sound hIn hT) hF
  · cases gen

end Xylem.Proofs.Core.HolEntry
