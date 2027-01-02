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

def Holds (env : ValEnv) : HolTerm → Prop
  | .and a b => Holds env a ∧ Holds env b
  | .le a b => ∃ m n, number env a = some m ∧ number env b = some n ∧ m ≤ n
  | .app (.const "Float.isFinite" _) t => ∃ f, read env t = some (.float f) ∧ (!f.isNaN && !f.isInf)
  | .app (.const "Float32.isFinite" _) t => ∃ f, read env t = some (.float32 f) ∧ (!f.isNaN && !f.isInf)
  | _ => False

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
      simpa [HolTerm.inI64, Holds, e, show number env (.intLit i64Min) = some i64Min from rfl, show number env (.intLit i64Max) = some i64Max from rfl, inI64Range] using r
  · cases L.byte rel
    cases hty with
    | byte n r => simp [HolTerm.inByte, HolTerm.byteToInt, Holds, number, he, unbox]; omega
  · cases L.float rel
    cases hty with
    | float f r => exact ⟨f, he, r⟩
  · cases L.float32 rel
    cases hty with
    | float32 f r => exact ⟨f, he, r⟩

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
