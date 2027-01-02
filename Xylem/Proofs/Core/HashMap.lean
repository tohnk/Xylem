import Std

/-! Consequences of Std.HashMap's one-step laws. A table is interpreted by
    its reads; the search path is separate from the contents. This lets us
    state the needed invariants (an empty slot, at most one matching key)
    explicitly. This is not a proof of the resizing algorithm. -/
namespace Xylem.Core.Probing

def walk (cap : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, i => i :: walk cap n (if i+1 = cap then 0 else i+1)

private theorem straight (c i n : Nat) (h : i + n ≤ c) : walk c n i = List.range' i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [walk, List.range'_succ]
    split
    · have : n = 0 := by omega
      subst n; rfl
    · rw [ih _ (by omega)]

private theorem rotated (c i n k : Nat) (h : i + n = c) (le : k ≤ c) (pos : 0 < n) :
    walk c (n+k) i = List.range' i n ++ List.range' 0 k := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_add, walk, List.range'_succ, List.cons_append]
    split
    · have : n = 0 := by omega
      subst n; simp [straight c 0 k (by omega)]
    · rw [ih _ (by omega) (by omega)]

/-- A full traversal from any valid start visits precisely the valid indices,
    each once. The last slot is not skipped when we wrap to zero. -/
theorem cycle (c i : Nat) (h : i < c) :
    (walk c c i).Nodup ∧ ∀ j, j ∈ walk c c i ↔ j < c := by
  have eq := rotated c i (c-i) i (by omega) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at eq
  rw [eq, List.nodup_append]
  refine ⟨⟨List.nodup_range' _, List.nodup_range' _, ?_⟩, ?_⟩
  · intro a ha b hb
    simp only [List.mem_range', Nat.one_mul] at ha hb
    omega
  · intro j
    simp only [List.mem_append, List.mem_range', Nat.one_mul, Nat.zero_add]
    constructor
    · rintro (⟨a, _, _⟩ | ⟨a, _, _⟩) <;> omega
    · intro hj
      by_cases hj' : j < i
      · exact .inr ⟨j, hj', rfl⟩
      · exact .inl ⟨j-i, by omega, by omega⟩

inductive Slot (K V : Type) where
  | empty | deleted | filled (k : K) (v : V)
open Slot
variable {K V : Type}
abbrev Table (K V : Type) := Nat → Slot K V
variable (t : Table K V) (p : K → Bool)

-- `p a` is the executable `eq a q`; no assumption that keys are integers.
def scan : List Nat → Option (Nat × K × V)
  | [] => none
  | i :: is => match t i with
    | empty => none
    | deleted => scan is
    | filled k v => if p k then some (i, k, v) else scan is

def write (i : Nat) (s : Slot K V) : Table K V := fun j => if j = i then s else t j

/-- A hit identifies the original key and value. Overwriting that cell
    changes exactly the value returned by the next search. -/
theorem change {is : List Nat} {i : Nat} {k : K} {v : V}
    (h : scan t p is = some (i,k,v)) (w : V) :
    i ∈ is ∧ t i = filled k v ∧ p k ∧ scan (write t i (filled k w)) p is = some (i,k,w) := by
  induction is with
  | nil => contradiction
  | cons j js ih =>
    rw [scan] at h
    cases hj : t j <;> simp only [hj] at h
    · contradiction
    · obtain ⟨a,b,c,d⟩ := ih h
      refine ⟨.tail _ a,b,c,?_⟩
      have : j ≠ i := by rintro rfl; simp [hj] at b
      rw [scan, show write t i (filled k w) j = deleted by simp [write, this, hj]]; exact d
    · split at h
      · cases h; exact ⟨.head _, hj, by assumption, by rw [scan]; simp [write, *]⟩
      · obtain ⟨a,b,c,d⟩ := ih h
        refine ⟨.tail _ a,b,c,?_⟩
        have : j ≠ i := by rintro rfl; rw [hj] at b; cases b; contradiction
        rw [scan, show write t i (filled k w) j = t j by simp [write, this], hj]
        simp [*]

/-- Only the selected key can be removed. Queries for which that key is
    a collision follow exactly the old probe path through the tombstone. -/
theorem collision (is : List Nat) {i : Nat} {k : K} {v : V} (h : t i = filled k v)
    (miss : ¬p k) : scan (write t i deleted) p is = scan t p is ∧
      ∀ w, scan (write t i (filled k w)) p is = scan t p is := by
  induction is with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons j js ih =>
    by_cases e : j = i
    · subst j; simp [scan, write, h, miss, ih.1, ih.2] at *
    · have unchanged (s) : write t i s j = t j := by simp [write, e]
      simp only [scan, unchanged, ih.1, ih.2, and_self, implies_true]

private theorem absent (is : List Nat)
    (h : ∀ i ∈ is, ∀ a b, t i = filled a b → ¬ p a) : scan t p is = none := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [scan]; cases hi : t i
    · rfl
    · exact ih (fun j hj => h j (.tail _ hj))
    · simp [h i (.head _) _ _ hi, ih (fun j hj => h j (.tail _ hj))]

theorem erase (is : List Nat) (i : Nat)
    (unique : ∀ j ∈ is, ∀ a b, t j = filled a b → p a → j = i) :
    scan (write t i deleted) p is = none := by
  apply absent
  intro j hj a b cell matchKey
  simp only [write] at cell
  split at cell
  · contradiction
  · exact ‹j ≠ i› (unique j hj a b cell matchKey)

-- Index selected by probeInsert. We keep the exhausted case distinct:
-- a full table with no free slot is not assumed to permit insertion.
def place (t : Table K V) (p : K → Bool) : Option Nat → List Nat → Option Nat
  | _, [] => none
  | old, i :: is => match t i with
    | empty => old.or (some i)
    | deleted => place t p (old.or (some i)) is
    | filled k _ => if p k then some i else place t p old is

theorem replaceFound {is : List Nat} {i : Nat} {a : K} {b : V}
    (hit : scan t p is = some (i,a,b)) (old : Option Nat) : place t p old is = some i := by
  induction is generalizing old with
  | nil => contradiction
  | cons j js ih =>
    rw [place]; rw [scan] at hit
    cases hj : t j <;> simp only [hj] at hit ⊢
    · contradiction
    · exact ih hit _
    · split at hit
      · cases hit; simp [*]
      · simp [*, ih hit old]

private theorem placed (q : K) (x : V) (ok : p q) (is : List Nat) (nd : is.Nodup)
    (space : ∃ j ∈ is, t j = empty) (old : Option Nat) :
    ∃ i, place t p old is = some i ∧ (old = some i ∨
      (i ∈ is ∧ scan (write t i (filled q x)) p is = some (i,q,x))) := by
  induction is generalizing old with
  | nil => simp at space
  | cons j js ih =>
    have now : scan (write t j (filled q x)) p (j :: js) = some (j,q,x) := by
      rw [scan]; simp [write, ok]
    have recStep (notEmpty : t j ≠ empty) := ih (List.nodup_cons.mp nd).2 (by simpa [notEmpty] using space)
    have advance (i) (mem : i ∈ js) (rest : scan (write t i (filled q x)) p js = some (i,q,x))
        (go : ∀ s : Slot K V, t j = s → match s with
          | empty => False | deleted => True | filled a _ => ¬ p a) :
        scan (write t i (filled q x)) p (j :: js) = some (i,q,x) := by
      have ne : j ≠ i := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ mem)
      rw [scan, show write t i (filled q x) j = t j by simp [write, ne]]
      have g := go _ rfl
      cases h : t j <;> simp [h, rest] at g ⊢
      simp [g]
    rw [place]; cases hj : t j
    · cases old with
      | some i => exact ⟨i, rfl, .inl rfl⟩
      | none => exact ⟨j, rfl, .inr ⟨.head _, now⟩⟩
    · obtain ⟨i, hi, seen | ⟨mem,rest⟩⟩ := recStep (by simp [hj]) (old.or (some j))
      · refine ⟨i, hi, ?_⟩
        cases old <;> simp at seen <;> subst i <;> simp [now]
      · exact ⟨i, hi, .inr ⟨.tail _ mem, advance i mem rest (by rintro _ rfl; simp [hj])⟩⟩
    · simp only; split
      · exact ⟨j, rfl, .inr ⟨.head _, now⟩⟩
      · obtain ⟨i, hi, seen | ⟨mem,rest⟩⟩ := recStep (by simp [hj]) old
        · exact ⟨i, hi, .inl seen⟩
        · exact ⟨i, hi, .inr ⟨.tail _ mem, advance i mem rest (by rintro _ rfl; simp [*])⟩⟩

/-- Read after insertion, with exactly the spare-slot and reflexivity
    assumptions needed by this model. No assumption about hash distribution. -/
theorem insert (c start : Nat) (h : start < c) (space : ∃ j, j < c ∧ t j = empty)
    (q : K) (x : V) (ok : p q) :
    ∃ i, place t p none (walk c c start) = some i ∧ i < c ∧
      scan (write t i (filled q x)) p (walk c c start) = some (i,q,x) := by
  obtain ⟨nd, mem⟩ := cycle _ _ h
  obtain ⟨j,hj,empty⟩ := space
  obtain ⟨i,hi,e | ⟨hi',r⟩⟩ := placed t p q x ok _ nd ⟨j,(mem j).mpr hj,empty⟩ none
  · contradiction
  · exact ⟨i,hi,(mem i).mp hi',r⟩

end Xylem.Core.Probing
