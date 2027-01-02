import Xylem.Proofs.Core.BytesHex

/-! The UUID scan laws interpreted on suffixes. Formatting inserts separators
before input bytes 4,6,8,10; parsing checks text offsets 8,13,18,23. Relate
those two schedules, and prove both directions without a v4-only restriction
on the parser. As in the Base64 model, all errors project to `none`. -/
namespace Xylem.Core.Uuid
open Ascii
open BytesHex (nibble foldCase)

def hex (n : Int) := if n < 10 then byte (48+n) else byte (87+n)
def hi (x : UInt8) := hex (val x / 16)
def lo (x : UInt8) := hex (val x % 16)
def pack (a b : UInt8) := byte (nibble a * 16 + nibble b)

private theorem one (x : UInt8) : (hi x).toNat < 128 ∧ (lo x).toNat < 128 ∧
    ¬(nibble (hi x) < 0 ∨ nibble (lo x) < 0) ∧ pack (hi x) (lo x) = x := by
  revert x; decide

private theorem restore (a b : UInt8) (ok : ¬(nibble a < 0 ∨ nibble b < 0)) :
    [hi (pack a b), lo (pack a b)] = [foldCase a, foldCase b] := by
  -- Check the arithmetic formulation against the shared hex bit operations.
  have digit : ∀ c, nibble c ≤ 15 := by decide
  have same : ∀ i j : Fin 16,
      byte ((i.val : Int)*16+j.val) = BytesHex.pack i.val j.val := by decide
  have pair : ∀ x, [hi x, lo x] = BytesHex.pair x := by decide
  have ha := digit a; have hb := digit b
  have eq := same ⟨(nibble a).toNat, by omega⟩ ⟨(nibble b).toNat, by omega⟩
  simp only [Int.toNat_of_nonneg (show 0 ≤ nibble a by omega),
    Int.toNat_of_nonneg (show 0 ≤ nibble b by omega)] at eq
  rw [pair, pack, eq, BytesHex.restore a b ok]

def gap (i : Nat) : Bool := i == 4 || i == 6 || i == 8 || i == 10
def dash (j : Nat) : Bool := j == 8 || j == 13 || j == 18 || j == 23

def pos (i : Nat) := 2*i + ([4,6,8,10].filter (· < i)).length

private theorem schedule (i : Nat) (h : i < 16) :
    pos i < 36 ∧ dash (pos i) = gap i ∧
    (if gap i then dash (pos i + 1) = false ∧ pos (i+1) = pos i + 3
     else pos (i+1) = pos i + 2) := by
  have all : ∀ i : Fin 16, pos i.val < 36 ∧ dash (pos i.val) = gap i.val ∧
      (if gap i.val then dash (pos i.val + 1) = false ∧ pos (i.val+1) = pos i.val + 3
       else pos (i.val+1) = pos i.val + 2) := by decide
  exact all ⟨i,h⟩

def write (i : Nat) : Bytes → Bytes
  | [] => []
  | x :: xs => (if gap i then [45] else []) ++ hi x :: lo x :: write (i+1) xs

def read (j : Nat) : Bytes → Option Bytes
  | [] => some []
  | a :: cs => if dash j then (if a = 45 then read (j+1) cs else none)
    else match cs with
      | [] => none
      | b :: rest => if nibble a < 0 ∨ nibble b < 0 then none
        else (read (j+2) rest).map (pack a b :: ·)

private theorem written (i : Nat) (xs : Bytes) (h : i + xs.length = 16) :
    pos i + (write i xs).length = 36 ∧ (∀ b ∈ write i xs, b.toNat < 128) ∧
    read (pos i) (write i xs) = some xs := by
  induction xs generalizing i with
  | nil => simp at h; subst i; exact ⟨rfl, by simp [write], rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons] at h
    obtain ⟨len,ascii,back⟩ := ih (i+1) (by omega)
    obtain ⟨ha,hb,ok,eq⟩ := one x
    obtain ⟨_,e,step⟩ := schedule i (by omega)
    cases g : gap i <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at step e
    · rw [step] at len back
      simp [write, g, ha, hb, read, e, ok, eq, back]; exact ⟨by omega, ascii⟩
    · rw [step.2] at len back
      simp [write, g, ha, hb, read, e, step.1, ok, eq, back]; exact ⟨by omega, ascii⟩

private theorem folded (j : Nat) (cs : Bytes) : read j (cs.map foldCase) = read j cs := by
  have n : ∀ x, nibble (foldCase x) = nibble x := by decide
  have d : ∀ x, foldCase x = 45 ↔ x = 45 := by decide
  match cs with
  | [] => rfl
  | [x] => simp [read, d]
  | x :: y :: ys =>
    have ih := folded (j+1) (y::ys)
    rw [List.map_cons] at ih
    rw [List.map_cons, List.map_cons, read]
    conv => rhs; rw [read]
    simp only [d, ih, pack, n, folded _ ys]

private theorem inverse (n i : Nat) (cs xs : Bytes) (endAt : i + n = 16)
    (len : pos i + cs.length = 36) (ok : read (pos i) cs = some xs) :
    xs.length = n ∧ write i xs = cs.map foldCase := by
  induction n generalizing i cs xs with
  | zero =>
    simp at endAt; subst i; rw [show pos 16 = 36 from rfl] at len
    have : cs = [] := List.length_eq_zero_iff.mp (by omega)
    subst cs; cases ok; exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨lt,e,step⟩ := schedule i (by omega)
    have digits (j : Nat) (txt : Bytes) (atPair : dash j = false) (next : pos (i+1) = j+2)
        (fits : j + txt.length = 36) (success : read j txt = some xs) :
        ∃ x ys, xs = x :: ys ∧ ys.length = n ∧ hi x :: lo x :: write (i+1) ys = txt.map foldCase := by
      match txt with
      | [] =>
        have bound : pos (i+1) ≤ 36 := by
          by_cases last : i+1 = 16
          · rw [last]; decide
          · exact Nat.le_of_lt (schedule _ (by omega)).1
        simp at fits; omega
      | [_] => simp [read,atPair] at success
      | a::b::rest =>
        rw [read, ite_eq_right (by simp [atPair])] at success
        split at success
        · contradiction
        rename_i good
        obtain ⟨ys,tail,rfl⟩ := Option.map_eq_some_iff.mp success
        obtain ⟨l,r⟩ := ih (i+1) rest ys (by omega) (by simp at fits; omega) (by rw [next]; exact tail)
        have same := restore a b good
        simp only [List.cons.injEq, and_true] at same
        exact ⟨_,_,rfl,l,by simp [r,same]⟩
    cases g : gap i <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at e step
    · obtain ⟨x,ys,rfl,l,r⟩ := digits _ _ e step len ok
      exact ⟨by simp [l], by simpa [write,g] using r⟩
    · cases cs with
      | nil => simp at len; omega
      | cons a cs =>
        rw [read.eq_def] at ok; simp only [e, ↓reduceIte] at ok
        split at ok
        · subst a
          obtain ⟨x,ys,rfl,l,r⟩ := digits _ _ step.1 step.2 (by simp at len; omega) ok
          exact ⟨by simp [l], by simpa [write,g,show foldCase 45 = 45 from rfl] using congrArg (45 :: ·) r⟩
        · contradiction

-- Interpret the checked loop equations on the unread suffix; a push is a
-- singleton append. These are accumulator laws, not assumptions of inverses.
abbrev Writer := Nat → Bytes → Bytes → Bytes
abbrev Reader := Nat → Bytes → Bytes → Option Bytes

structure WriteLaws (run : Writer) : Prop where
  done : ∀ i acc, run i [] acc = acc
  step : ∀ i x xs acc, run i (x::xs) acc = run (i+1) xs
    ((if gap i then acc ++ [45] else acc) ++ [hi x,lo x])

structure ReadLaws (run : Reader) : Prop where
  done : ∀ j acc, run j [] acc = some acc
  sep : ∀ j x xs acc, dash j → run j (x::xs) acc = if x = 45 then run (j+1) xs acc else none
  short : ∀ j x acc, dash j = false → run j [x] acc = none
  step : ∀ j a b cs acc, dash j = false → run j (a::b::cs) acc =
    if nibble a < 0 ∨ nibble b < 0 then none else run (j+2) cs (acc ++ [pack a b])

theorem WriteLaws.eq {run} (h : WriteLaws run) (i : Nat) (xs acc : Bytes) :
    run i xs acc = acc ++ write i xs := by
  induction xs generalizing i acc with
  | nil => simp [h.done,write]
  | cons x xs ih => rw [h.step,ih,write]; cases gap i <;> simp

theorem ReadLaws.eq {run} (h : ReadLaws run) (j : Nat) (cs acc : Bytes) :
    run j cs acc = (read j cs).map (acc ++ ·) := by
  match cs with
  | [] => simp [h.done,read]
  | x :: xs =>
    cases d : dash j with
    | true =>
      rw [h.sep _ _ _ _ d,read.eq_def]; simp only [d, ↓reduceIte]
      split
      · exact h.eq _ xs _
      · rfl
    | false =>
      match xs with
      | [] => simp [h.short _ _ _ d,read,d]
      | y :: ys =>
        rw [h.step _ _ _ _ _ d,read]; simp only [d,Bool.false_eq_true,↓reduceIte]
        split
        · rfl
        · rw [h.eq _ ys]; simp [Function.comp_def]

def v4 (xs : Bytes) : Bytes :=
  (xs.set 6 ((xs[6]! &&& 15) ||| 64)).set 8 ((xs[8]! &&& 63) ||| 128)

theorem maskBits (b : UInt8) :
    (((b &&& 15) ||| 64) >>> 4 = 4 ∧ ((b &&& 15) ||| 64) &&& 15 = b &&& 15) ∧
    (((b &&& 63) ||| 128) >>> 6 = 2 ∧ ((b &&& 63) ||| 128) &&& 63 = b &&& 63) := by
  revert b; decide

structure Laws (format gen : Bytes → Option String) (parse : String → Option Bytes) : Prop where
  render : ∃ run, WriteLaws run ∧ ∀ xs s, xs.length = 16 →
    evalUnary .stringFromUtf8 (.array ((run 0 xs []).map fun b => .byte b.toNat)) (.adt "Result") =
      .ok (.ctor "Result" 1 [.string s]) → format xs = some s
  input : ∃ run, ReadLaws run ∧ ∀ s, parse s = if (bytes s).length = 36 then run 0 (bytes s) [] else none
  random : ∀ xs, xs.length = 16 → gen xs = format (v4 xs)

variable {format gen : Bytes → Option String} {parse : String → Option Bytes}

theorem Laws.roundTrip (h : Laws format gen parse) (xs : Bytes) (len : xs.length = 16) :
    ∃ s, format xs = some s ∧ (bytes s).length = 36 ∧ parse s = some xs := by
  obtain ⟨w,hw,out⟩ := h.render
  obtain ⟨r,hr,start⟩ := h.input
  obtain ⟨len',ascii,back⟩ := written 0 xs (by omega)
  rw [show pos 0 = 0 from rfl,Nat.zero_add] at len'
  obtain ⟨chars,ok⟩ := Ascii.utf8 _ ascii
  refine ⟨_,out xs _ len (by simpa [hw.eq] using ok), by rw [chars,len'], ?_⟩
  simpa [start,chars,len',hr.eq,pos] using back

theorem Laws.generated (h : Laws format gen parse) (xs : Bytes) (len : xs.length = 16) :
    ∃ s, gen xs = some s ∧ (bytes s).length = 36 ∧ parse s = some (v4 xs) := by
  rw [h.random xs len]; exact h.roundTrip _ (by simp [v4,len])

theorem Laws.acceptsExactly (h : Laws format gen parse) (s : String) (xs : Bytes) :
    parse s = some xs ↔ xs.length = 16 ∧ (bytes s).map foldCase = write 0 xs := by
  obtain ⟨r,hr,start⟩ := h.input
  simp [start,hr.eq]
  constructor
  · rintro ⟨len,ok⟩
    obtain ⟨l,e⟩ := inverse 16 0 (bytes s) xs rfl (by simpa [pos] using len) ok
    exact ⟨l,e.symm⟩
  · rintro ⟨len,eq⟩
    obtain ⟨l,_,back⟩ := written 0 xs (by omega)
    rw [← eq,List.length_map] at l
    rw [← folded,eq]; exact ⟨by simpa [pos] using l,back⟩

end Xylem.Core.Uuid
