import Xylem.Proofs.Core.Ascii

/-! Interpret `Std.Base64.hol` over lists. `read` projects all four errors to
    `none`; their precedence and exact byte offsets are checked in HOL. Here
    we prove losslessness and the converse: *only* canonical texts, with the
    documented optional padding for the URL alphabet, are accepted. -/
namespace Xylem.Core.Base64
open Ascii

private theorem cast (x : UInt8) (n : Int) (h : n = val x) : byte n = x := by
  subst n
  exact UInt8.toNat_inj.mp (by have := x.toNat_lt; have h := (fits (val x) (by unfold val; omega)).1; unfold val at *; omega)

def enc (u : Bool) (x : Int) : UInt8 :=
  if x < 26 then byte (65 + x) else if x < 52 then byte (97 + (x - 26))
  else if x < 62 then byte (48 + (x - 52)) else if x = 62 then (if u then 45 else 43)
  else if u then 95 else 47

def dec (u : Bool) (c : UInt8) : Int :=
  let b := val c
  if 65 ≤ b ∧ b ≤ 90 then b - 65 else if 97 ≤ b ∧ b ≤ 122 then b - 97 + 26
  else if 48 ≤ b ∧ b ≤ 57 then b - 48 + 52
  else if ¬u ∧ b = 43 then 62 else if ¬u ∧ b = 47 then 63
  else if u ∧ b = 45 then 62 else if u ∧ b = 95 then 63 else -1

private theorem digit (u : Bool) (x : Int) (h : 0 ≤ x ∧ x ≤ 63) :
    dec u (enc u x) = x ∧ (enc u x).toNat < 128 ∧ enc u x ≠ 61 := by
  have all : ∀ u : Bool, ∀ n : Fin 64,
      dec u (enc u n.val) = n.val ∧ (enc u n.val).toNat < 128 ∧ enc u n.val ≠ 61 := by decide
  simpa only [Int.toNat_of_nonneg h.1] using all u ⟨x.toNat, by omega⟩

private theorem inverse : ∀ u c, ¬dec u c < 0 → dec u c ≤ 63 ∧ enc u (dec u c) = c := by decide

abbrev a0 (x : UInt8) := val x / 4
abbrev a1 (x y : UInt8) := val x % 4 * 16 + val y / 16
abbrev a2 (y z : UInt8) := val y % 16 * 4 + val z / 64
abbrev a3 (z : UInt8) := val z % 64
abbrev b0 (a b : Int) := byte (a * 4 + b / 16)
abbrev b1 (b c : Int) := byte (b % 16 * 16 + c / 4)
abbrev b2 (c d : Int) := byte (c % 4 * 64 + d)

-- p controls padding independently of the alphabet, like encodeLoop.
def encode (u p : Bool) : Bytes → Bytes
  | [] => []
  | [x] => enc u (a0 x) :: enc u (a1 x 0) :: (if p then [61,61] else [])
  | [x,y] => enc u (a0 x) :: enc u (a1 x y) :: enc u (a2 y 0) :: (if p then [61] else [])
  | x :: y :: z :: xs => enc u (a0 x) :: enc u (a1 x y) :: enc u (a2 y z) :: enc u (a3 z) :: encode u p xs

def read (u : Bool) : Bytes → Option Bytes
  | [] => some []
  | [_] => none
  | [x,y] => if dec u x < 0 ∨ dec u y < 0 ∨ dec u y % 16 ≠ 0 then none else some [b0 (dec u x) (dec u y)]
  | [x,y,z] => if dec u x < 0 ∨ dec u y < 0 ∨ dec u z < 0 ∨ dec u z % 4 ≠ 0 then none
    else some [b0 (dec u x) (dec u y), b1 (dec u y) (dec u z)]
  | x :: y :: z :: w :: xs =>
    let a := dec u x; let b := dec u y; let c := dec u z; let d := dec u w
    if a < 0 ∨ b < 0 then none
    else if z = 61 then
      if w ≠ 61 ∨ xs ≠ [] ∨ b % 16 ≠ 0 then none else some [b0 a b]
    else if w = 61 then
      if xs ≠ [] ∨ c < 0 ∨ c % 4 ≠ 0 then none else some [b0 a b, b1 b c]
    else if c < 0 ∨ d < 0 then none
    else (read u xs).map ([b0 a b, b1 b c, b2 c d] ++ ·)

def decode (u : Bool) (cs : Bytes) :=
  if (if u then cs.length % 4 = 1 else cs.length % 4 ≠ 0) then none else read u cs

private theorem group (u : Bool) (x y z : UInt8) :
    let a := enc u (a0 x); let b := enc u (a1 x y); let c := enc u (a2 y z); let d := enc u (a3 z)
    (∀ t ∈ [a,b,c,d], t.toNat < 128 ∧ ¬dec u t < 0 ∧ t ≠ 61) ∧
    b0 (dec u a) (dec u b) = x ∧ b1 (dec u b) (dec u c) = y ∧ b2 (dec u c) (dec u d) = z ∧
    (y = 0 → dec u b % 16 = 0) ∧ (z = 0 → dec u c % 4 = 0) := by
  have hx := x.toNat_lt; have hy := y.toNat_lt; have hz := z.toNat_lt
  obtain ⟨ha,ha'⟩ := digit u (a0 x) (by unfold a0 val; omega)
  obtain ⟨hb,hb'⟩ := digit u (a1 x y) (by unfold a1 val; omega)
  obtain ⟨hc,hc'⟩ := digit u (a2 y z) (by unfold a2 val; omega)
  obtain ⟨hd,hd'⟩ := digit u (a3 z) (by unfold a3 val; omega)
  dsimp only
  rw [ha, hb, hc, hd]
  refine ⟨?_, cast x _ ?_, cast y _ ?_, cast z _ ?_, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨ha'.1, by rw [ha]; unfold a0 val; omega, ha'.2⟩
    · exact ⟨hb'.1, by rw [hb]; unfold a1 val; omega, hb'.2⟩
    · exact ⟨hc'.1, by rw [hc]; unfold a2 val; omega, hc'.2⟩
    · exact ⟨hd'.1, by rw [hd]; unfold a3 val; omega, hd'.2⟩
  · unfold a0 a1 val; omega
  · unfold a1 a2 val; omega
  · unfold a2 a3 val; omega
  · rintro rfl; simp [a1, val]
  · rintro rfl; simp [a2, val]

theorem length (u p : Bool) (xs : Bytes) :
    (encode u p xs).length = if p then 4 * ((xs.length + 2) / 3) else (4 * xs.length + 2) / 3 := by
  match xs with
  | [] | [_] | [_,_] => cases p <;> simp [encode]
  | x :: y :: z :: xs =>
    rw [encode]; simp only [List.length_cons, length u p xs]; split <;> omega

private theorem written (u p : Bool) (xs : Bytes) :
    (∀ t ∈ encode u p xs, t.toNat < 128) ∧ read u (encode u p xs) = some xs := by
  match xs with
  | [] => simp [encode, read]
  | [x] =>
    obtain ⟨abc,hx,_,_,hb,_⟩ := group u x 0 0
    simp only [List.forall_mem_cons] at abc
    obtain ⟨⟨a,ha,_⟩,⟨b,hb',_⟩,_⟩ := abc
    cases p <;> simp [encode, read, a,b,ha,hb',hb rfl,hx]
  | [x,y] =>
    obtain ⟨abc,hx,hy,_,_,hc⟩ := group u x y 0
    simp only [List.forall_mem_cons] at abc
    obtain ⟨⟨a,ha,_⟩,⟨b,hb,_⟩,⟨c,hc',ne⟩,_⟩ := abc
    cases p <;> simp [encode, read, a,b,c,ha,hb,hc',hc rfl,hx,hy,ne]
  | x :: y :: z :: xs =>
    obtain ⟨abc,hx,hy,hz,_⟩ := group u x y z
    simp only [List.forall_mem_cons] at abc
    obtain ⟨⟨a,ha,_⟩,⟨b,hb,_⟩,⟨c,hc,nc⟩,⟨d,hd,nd⟩,_⟩ := abc
    obtain ⟨asc,eq⟩ := written u p xs
    rw [encode, read]
    simp [a,b,c,d,ha,hb,hc,hd,nc,nd,hx,hy,hz,eq]
    exact asc

theorem roundTrip (u p : Bool) (hp : p ∨ u) (xs : Bytes) :
    decode u (encode u p xs) = some xs := by
  unfold decode
  rw [length, ite_eq_right, (written u p xs).2]
  cases u <;> cases p <;> simp at hp ⊢ <;> omega

private theorem rebuild (a b c d : Int) (ha : 0 ≤ a ∧ a ≤ 63) (hb : 0 ≤ b ∧ b ≤ 63)
    (hc : 0 ≤ c ∧ c ≤ 63) (hd : 0 ≤ d ∧ d ≤ 63) :
    a0 (b0 a b) = a ∧ a1 (b0 a b) (b1 b c) = b ∧ a2 (b1 b c) (b2 c d) = c ∧ a3 (b2 c d) = d ∧
    (b % 16 = 0 → a1 (b0 a b) 0 = b) ∧ (c % 4 = 0 → a2 (b1 b c) 0 = c) := by
  have x := (fits (a * 4 + b / 16) (by omega)).1
  have y := (fits (b % 16 * 16 + c / 4) (by omega)).1
  have z := (fits (c % 4 * 64 + d) (by omega)).1
  simp only [a0,a1,a2,a3,b0,b1,b2,x,y,z,show val 0 = 0 by rfl]
  omega

private theorem two (u p : Bool) (x y : UInt8) (ha : ¬dec u x < 0) (hb : ¬dec u y < 0)
    (pad : dec u y % 16 = 0) :
    encode u p [b0 (dec u x) (dec u y)] = x :: y :: (if p then [61,61] else []) := by
  obtain ⟨a,e⟩ := inverse u x ha; obtain ⟨b,f⟩ := inverse u y hb
  obtain ⟨h,_,_,_,k,_⟩ := rebuild (dec u x) (dec u y) 0 0 (by omega) (by omega) (by decide) (by decide)
  rw [encode,h,k pad,e,f]

private theorem three (u p : Bool) (x y z : UInt8) (ha : ¬dec u x < 0) (hb : ¬dec u y < 0)
    (hc : ¬dec u z < 0) (pad : dec u z % 4 = 0) :
    encode u p [b0 (dec u x) (dec u y), b1 (dec u y) (dec u z)] = x :: y :: z :: (if p then [61] else []) := by
  obtain ⟨a,e⟩ := inverse u x ha; obtain ⟨b,f⟩ := inverse u y hb; obtain ⟨c,g⟩ := inverse u z hc
  obtain ⟨h,k,_,_,_,l⟩ := rebuild (dec u x) (dec u y) (dec u z) 0 (by omega) (by omega) (by omega) (by decide)
  rw [encode,h,k,l pad,e,f,g]

private theorem canonical (u : Bool) (cs xs : Bytes) (ok : read u cs = some xs) :
    ∃ p, encode u p xs = cs := by
  match cs with
  | [] => rw [read] at ok; cases ok; exact ⟨false, rfl⟩
  | [_] => rw [read] at ok; contradiction
  | [x,y] =>
    rw [read] at ok; split at ok
    · contradiction
    · rename_i h; simp only [not_or, ne_eq, Decidable.not_not] at h; cases ok
      exact ⟨false, two u false x y h.1 h.2.1 h.2.2⟩
  | [x,y,z] =>
    rw [read] at ok; split at ok
    · contradiction
    · rename_i h; simp only [not_or, ne_eq, Decidable.not_not] at h; cases ok
      exact ⟨false, three u false x y z h.1 h.2.1 h.2.2.1 h.2.2.2⟩
  | x :: y :: z :: w :: cs =>
    rw [read] at ok; dsimp only at ok; split at ok
    · contradiction
    rename_i h; obtain ⟨ha,hb⟩ := not_or.mp h
    split at ok
    · subst z; split at ok
      · contradiction
      · rename_i h; simp only [not_or, ne_eq, Decidable.not_not] at h
        obtain ⟨rfl,rfl,pad⟩ := h; cases ok
        exact ⟨true, two u true x y ha hb pad⟩
    split at ok
    · subst w; split at ok
      · contradiction
      · rename_i h; simp only [not_or, ne_eq, Decidable.not_not] at h
        obtain ⟨rfl,hc,pad⟩ := h; cases ok
        exact ⟨true, three u true x y z ha hb hc pad⟩
    split at ok
    · contradiction
    rename_i h; obtain ⟨hc,hd⟩ := not_or.mp h
    obtain ⟨ys,tail,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨p,eq⟩ := canonical u cs ys tail
    obtain ⟨a,e⟩ := inverse u x ha; obtain ⟨b,f⟩ := inverse u y hb
    obtain ⟨c,g⟩ := inverse u z hc; obtain ⟨d,i⟩ := inverse u w hd
    obtain ⟨j,k,l,m,_⟩ := rebuild (dec u x) (dec u y) (dec u z) (dec u w) (by omega) (by omega) (by omega) (by omega)
    exact ⟨p, by simp [encode,j,k,l,m,e,f,g,i,eq]⟩

private theorem padded (u : Bool) (xs : Bytes) (h : (encode u false xs).length % 4 = 0) :
    encode u true xs = encode u false xs := by
  match xs with
  | [] => rfl
  | [_] | [_,_] => simp [encode] at h
  | x :: y :: z :: xs =>
    rw [encode, encode, padded u xs]; rw [encode] at h; simp only [List.length_cons] at h; omega

/-- Two-sided specification. Among other things this rules out ignoring the
    low four/two bits, a mixed alphabet, and nonterminal or partial padding. -/
theorem accepts (u : Bool) (cs xs : Bytes) : decode u cs = some xs ↔
    cs = encode u true xs ∨ (u ∧ cs = encode u false xs) := by
  constructor
  · unfold decode; by_cases bad : (if u then cs.length % 4 = 1 else cs.length % 4 ≠ 0)
    · rw [ite_eq_left bad]; intro h; contradiction
    · rw [ite_eq_right bad]; intro ok
      obtain ⟨p,rfl⟩ := canonical u cs xs ok
      cases p
      · cases u
        · exact Or.inl (padded false xs (by simpa using bad)).symm
        · exact Or.inr ⟨rfl,rfl⟩
      · exact Or.inl rfl
  · rintro (rfl | ⟨h,rfl⟩)
    · exact roundTrip u true (Or.inl rfl) xs
    · exact roundTrip u false (Or.inr h) xs

-- Project the HOL scans onto the unprocessed suffix and the accumulator.
-- In `last`, encode/read only evaluate a non-recursive branch. All four
-- full-group digit tests must pass to continue, even on the last group.
abbrev Writer := Bytes → Bytes → Bytes
abbrev Reader := Bytes → Bytes → Option Bytes

structure WriteLaws (u p : Bool) (run : Writer) : Prop where
  last : ∀ xs acc, xs.length < 3 → run xs acc = acc ++ encode u p xs
  step : ∀ x y z xs acc, run (x::y::z::xs) acc = run xs
    (acc ++ [enc u (a0 x), enc u (a1 x y), enc u (a2 y z), enc u (a3 z)])

def continues (u : Bool) : Bytes → Prop
  | x::y::z::w::_ => ¬(dec u x < 0 ∨ dec u y < 0) ∧ z ≠ 61 ∧ w ≠ 61 ∧ ¬(dec u z < 0 ∨ dec u w < 0)
  | _ => False

structure ReadLaws (u : Bool) (run : Reader) : Prop where
  last : ∀ cs acc, ¬continues u cs → run cs acc = (read u cs).map (acc ++ ·)
  step : ∀ x y z w cs acc, continues u (x::y::z::w::cs) →
    run (x::y::z::w::cs) acc = run cs (acc ++
      [b0 (dec u x) (dec u y), b1 (dec u y) (dec u z), b2 (dec u z) (dec u w)])

theorem WriteLaws.eq {u p run} (h : WriteLaws u p run) (xs acc : Bytes) :
    run xs acc = acc ++ encode u p xs := by
  match xs with
  | [] | [_] | [_,_] => exact h.last _ _ (by simp)
  | x::y::z::xs => rw [h.step, h.eq xs, encode, List.append_assoc]; rfl

theorem ReadLaws.eq {u run} (h : ReadLaws u run) (cs acc : Bytes) :
    run cs acc = (read u cs).map (acc ++ ·) := by
  by_cases cont : continues u cs
  · match cs with
    | [] | [_] | [_,_] | [_,_,_] => simp [continues] at cont
    | x::y::z::w::cs =>
      rw [h.step _ _ _ _ _ _ cont, h.eq cs, read]
      obtain ⟨a,b,c,d⟩ := cont
      simp [a,b,c,d,Function.comp_def]
  · exact h.last _ _ cont

/-- String entry points interpreted by the checked scan equations, the
    interpreter's strict UTF-8 primitive, and the public length filter. -/
structure Laws (u : Bool) (put : Bytes → String) (get : String → Option Bytes) : Prop where
  write : ∃ run, WriteLaws u (!u) run ∧ ∀ xs s,
    evalUnary .stringFromUtf8 (.array ((run xs []).map fun b => .byte b.toNat)) (.adt "Result") =
      .ok (.ctor "Result" 1 [.string s]) → put xs = s
  parse : ∃ run, ReadLaws u run ∧ ∀ s, get s =
    if (if u then (bytes s).length % 4 = 1 else (bytes s).length % 4 ≠ 0) then none else run (bytes s) []

variable {u : Bool} {put : Bytes → String} {get : String → Option Bytes}

theorem Laws.output (h : Laws u put get) (xs : Bytes) : bytes (put xs) = encode u (!u) xs := by
  obtain ⟨run,law,finish⟩ := h.write
  obtain ⟨back,ok⟩ := Ascii.utf8 _ (written u (!u) xs).1
  rw [finish xs _ (by simpa [law.eq] using ok)]; exact back

theorem Laws.input (h : Laws u put get) (s : String) : get s = decode u (bytes s) := by
  obtain ⟨run,law,start⟩ := h.parse
  simp [start,law.eq,decode]

theorem Laws.roundTrip (h : Laws u put get) (xs : Bytes) : get (put xs) = some xs ∧
    (bytes (put xs)).length = if u then (4 * xs.length + 2) / 3 else 4 * ((xs.length + 2) / 3) := by
  rw [h.input,h.output,length]
  exact ⟨Base64.roundTrip u (!u) (by cases u <;> decide) xs, by cases u <;> rfl⟩

theorem Laws.acceptsExactly (h : Laws u put get) (s : String) (xs : Bytes) : get s = some xs ↔
    bytes s = encode u true xs ∨ (u ∧ bytes s = encode u false xs) := by rw [h.input, accepts]

end Xylem.Core.Base64
