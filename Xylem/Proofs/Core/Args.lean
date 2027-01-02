import Std

/-! Consequences of the one-step laws in Std/Args.hol, interpreting arrays as
    lists and the map by its lookups (i.e. assuming ordinary insert semantics).
    No assumption about the layout or resizing of a particular HashMap. -/
namespace Xylem.Core.Arguments

inductive Action where
  | flag (key : String)
  | assign (key value : String)
  | positional (arg : String)
open Action

structure State where
  flags : List String
  lookup : String → Option String
  pos : List String

def step (s : State) : Action → State
  | flag k => { s with flags := if k ∈ s.flags then s.flags else s.flags ++ [k] }
  | assign k v => { s with lookup := fun q => if q = k then some v else s.lookup q }
  | positional x => { s with pos := s.pos ++ [x] }

def candidate (x : String) : Bool := x.startsWith "-" && x.utf8ByteSize > 1

abbrev Split := String → Option (String × String)

-- Independent of the accumulators. Inline values take priority over the
-- value-option list. A two-token option consumes its second token as data.
def actions (split : Split) (vs : List String) : List String → List Action
  | [] => []
  | x :: xs =>
    if x = "--" then xs.map positional
    else if candidate x then
      match split x with
      | some (k,v) => assign k v :: actions split vs xs
      | none => match xs with
        | y :: ys => if x ∈ vs then assign x y :: actions split vs ys
                     else flag x :: actions split vs (y :: ys)
        | [] => [flag x]
    else positional x :: actions split vs xs

abbrev Loop := Nat → Nat → Bool → State → State

-- Only the suffix reachable from parseWithValueOptions is needed. The
-- hypotheses here are the done, literal, delimiter, positional, inline,
-- pair and flag equations respectively, specialized to a fixed argv.
structure Laws (a vs : List String) (cut : Split) (run : Loop) : Prop where
  done : ∀ b s, run a.length 0 b s = s
  literal : ∀ i n s (h : i < a.length), i + (n+1) = a.length →
    run i (n+1) true s = run (i+1) n true (step s (positional a[i]))
  stop : ∀ i n s (h : i < a.length), i + (n+1) = a.length → a[i] = "--" →
    run i (n+1) false s = run (i+1) n true s
  pos : ∀ i n s (h : i < a.length), i + (n+1) = a.length → a[i] ≠ "--" → ¬candidate a[i] →
    run i (n+1) false s = run (i+1) n false (step s (positional a[i]))
  inlineVal : ∀ i n s k v (h : i < a.length), i + (n+1) = a.length → a[i] ≠ "--" → candidate a[i] →
    cut a[i] = some (k,v) → run i (n+1) false s = run (i+1) n false (step s (assign k v))
  pair : ∀ i n s (h : i+1 < a.length), i + (n+2) = a.length → a[i] ≠ "--" → candidate a[i] →
    cut a[i] = none → a[i] ∈ vs → run i (n+2) false s = run (i+2) n false (step s (assign a[i] a[i+1]))
  bare : ∀ i n s (h : i < a.length), i + (n+1) = a.length → a[i] ≠ "--" → candidate a[i] →
    cut a[i] = none → ¬(a[i] ∈ vs ∧ i+1 < a.length) →
    run i (n+1) false s = run (i+1) n false (step s (flag a[i]))

variable {a vs : List String} {cut : Split} {run : Loop}

theorem literalSuffix (laws : Laws a vs cut run) (i n : Nat) (s : State) (len : i + n = a.length) :
    run i n true s = { s with pos := s.pos ++ a.drop i } := by
  induction n generalizing i s with
  | zero => simp [show i = a.length by omega, laws.done]
  | succ n ih =>
    have h : i < a.length := by omega
    rw [laws.literal i n s h len, ih _ _ (by omega), List.drop_eq_getElem_cons h]
    simp [step]

private theorem literalFold (xs : List String) (s : State) :
    (xs.map positional).foldl step s = { s with pos := s.pos ++ xs } := by
  induction xs generalizing s <;> simp [*, step]

theorem exactScan (laws : Laws a vs cut run) (i n : Nat) (s : State) (len : i + n = a.length) :
    run i n false s = (actions cut vs (a.drop i)).foldl step s := by
  induction n using Nat.strongRecOn generalizing i s with
  | ind n ih =>
    cases n with
    | zero => simp [show i = a.length by omega, laws.done, actions]
    | succ n =>
      have h : i < a.length := by omega
      have one := ih n (by omega) (i+1)
      rw [List.drop_eq_getElem_cons h, actions.eq_def]
      simp only
      by_cases stop : a[i] = "--"
      · rw [laws.stop i n s h len stop, ite_eq_left stop, literalFold, literalSuffix laws _ _ _ (by omega)]
      rw [ite_eq_right stop]
      by_cases opt : candidate a[i]
      · rw [ite_eq_left opt]
        cases hc : cut a[i] with
        | some kv =>
          obtain ⟨k,v⟩ := kv
          rw [laws.inlineVal i n s k v h len stop opt hc, one _ (by omega)]
          rfl
        | none =>
          cases n with
          | zero =>
            rw [laws.bare i 0 s h len stop opt hc (by omega), show i+1 = a.length by omega,
              laws.done, List.drop_length]; rfl
          | succ n =>
            have h' : i+1 < a.length := by omega
            by_cases hv : a[i] ∈ vs
            · rw [laws.pair i n s h' len stop opt hc hv, ih n (by omega) _ _ (by omega),
                List.drop_eq_getElem_cons h']
              simp [hv]
            · rw [laws.bare i _ s h len stop opt hc (by simp [hv]), one _ (by omega),
                List.drop_eq_getElem_cons h']
              simp [hv]
      · rw [ite_eq_right opt, laws.pos i n s h len stop opt, one _ (by omega)]; rfl

def values (key : String) : Action → Option String
  | assign k v => if key = k then some v else none
  | _ => none

def flags : Action → Option String | flag k => some k | _ => none
def positions : Action → Option String | positional x => some x | _ => none

-- Characterize the result from the trace, not by running the parser again.
theorem observations (xs : List Action) (q : String) (s : State) (unique : s.flags.Nodup) :
    let out := xs.foldl step s
    out.flags.Nodup ∧ (q ∈ out.flags ↔ q ∈ s.flags ∨ q ∈ xs.filterMap flags) ∧
    out.pos = s.pos ++ xs.filterMap positions ∧
    out.lookup q = (xs.filterMap (values q)).getLast?.or (s.lookup q) := by
  induction xs generalizing s with
  | nil => simp [unique]
  | cons x xs ih =>
    have valid : (step s x).flags.Nodup := by
      cases x <;> simp [step, unique]
      split
      · exact unique
      · simp [List.nodup_append, unique]; rintro _ he rfl; contradiction
    have ⟨a,b,c,d⟩ := ih _ valid
    simp only [List.foldl_cons, a, b, c, d, true_and]
    cases x with
    | positional x => simp [List.filterMap_cons, positions, flags, step, values]
    | flag k =>
      by_cases hk : k ∈ s.flags
      · by_cases e : q = k <;> simp [List.filterMap_cons, positions, flags, step, values, hk, e]
      · simp [List.filterMap_cons, positions, flags, step, values, hk, or_assoc]
    | assign k v =>
      by_cases hk : q = k
      · subst q
        simp only [step, ite_true, List.filterMap_cons, positions, flags, values]
        cases xs.filterMap (values k) <;> simp [List.getLast?_eq_some_getLast]
      · simp [List.filterMap_cons, positions, flags, step, values, hk]

end Xylem.Core.Arguments
