import Std

/-! Consequences of the March-based equations in `std/Std/Date.hol` over
    mathematical integers. The independent domain below uses the usual
    January–December month lengths and Gregorian divisibility test. -/
namespace Xylem.Core.Date

def leap (y : Int) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

def monthLength (y m : Int) : Int :=
  if m = 2 then (if leap y then 29 else 28) else
  if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

def valid (y m d : Int) := 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ monthLength y m

-- March 1 of year y, relative to March 1 of year 0.
def start (y : Int) := 365*y + y/4 - y/100 + y/400
def offset (p : Int) := (153*p + 2)/5

def yearOf (n : Int) := (n - n/1460 + n/36524 - n/146096)/365

def days (y m d : Int) :=
  start (if m ≤ 2 then y - 1 else y) + offset (if 2 < m then m - 3 else m + 9) + d - 719469

def civil (days : Int) : Int × Int × Int :=
  let z := days + 719468
  let n := z % 146097
  let y := yearOf n
  let d := n - (365*y + y/4 - y/100)
  let p := (5*d + 2)/153
  let m := if p < 10 then p + 3 else p - 9
  (if m ≤ 2 then y + z/146097*400 + 1 else y + z/146097*400, m, d - offset p + 1)

private theorem periodic (q y : Int) : start (y + 400*q) = start y + 146097*q := by
  unfold start; omega

private theorem yearLength (y : Int) :
    start (y+1) - start y = if leap (y+1) then 366 else 365 := by
  simp only [start, leap, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  split <;> omega

-- Check just two endpoints per year. Monotonicity covers the intervening days.
set_option maxRecDepth 8192 in
private theorem endpoints (y : Int) (h : 0 ≤ y) (k : y < 400) :
    yearOf (start y) = y ∧ yearOf (start (y+1)-1) = y := by
  have all : ∀ i : Fin 400, let n : Int := i.val
      yearOf (start n) = n ∧ yearOf (start (n+1)-1) = n := by decide
  simpa [Int.toNat_of_nonneg h] using all ⟨y.toNat, by omega⟩

private theorem mono (a b : Int) (ha : 0 ≤ a) (h : a ≤ b) (lim : b < 146097) : yearOf a ≤ yearOf b := by
  have h₁ : a - a/1460 ≤ b - b/1460 := by omega
  have h₂ : a/36524 - a/146096 ≤ b/36524 - b/146096 := by
    by_cases e : b = 146096
    · by_cases e' : a = b
      · subst a; exact Int.le_refl _
      · have : a/36524 ≤ 3 := by omega
        subst b
        change _ ≤ (3 : Int)
        have : 0 ≤ a/146096 := by omega
        omega
    · have : b/146096 = 0 := by omega
      have : a/146096 = 0 := by omega
      have : a/36524 ≤ b/36524 := by omega
      omega
  unfold yearOf
  exact Int.ediv_le_ediv (by decide) (by omega)

private theorem eraYear (n : Int) (hn : 0 ≤ n) (hi : n < 146097) :
    0 ≤ yearOf n ∧ yearOf n < 400 ∧ start (yearOf n) ≤ n ∧ n < start (yearOf n + 1) := by
  have h₀ : (0 : Int) ≤ yearOf n := mono 0 n (by decide) hn hi
  have h₁ : yearOf n ≤ 399 := mono n 146096 hn (by omega) (by decide)
  refine ⟨h₀, by omega, ?_, ?_⟩
  · apply Classical.byContradiction; intro h
    have pos : 0 < yearOf n := by
      apply Classical.byContradiction; intro k
      rw [show yearOf n = 0 by omega] at h
      exact h hn
    have fin : start (yearOf n) - 1 < 146097 := by unfold start; omega
    have bound := mono n (start (yearOf n) - 1) hn (by omega) fin
    have e := (endpoints (yearOf n - 1) (by omega) (by omega)).2
    rw [Int.sub_add_cancel] at e
    omega
  · apply Classical.byContradiction; intro h
    have small : yearOf n + 1 < 400 := by
      apply Classical.byContradiction; intro k
      rw [show yearOf n + 1 = 400 by omega] at h
      exact h hi
    have f := (endpoints (yearOf n+1) (by omega) small).1
    have bound := mono (start (yearOf n+1)) n (by unfold start; omega) (by omega) hi
    omega

private def yr (y month : Int) := if month ≤ 2 then y - 1 else y
private def idx (month : Int) := if 2 < month then month - 3 else month + 9
private def monthOf (p : Int) := if p < 10 then p + 3 else p - 9
private def yearAt (y p : Int) := if monthOf p ≤ 2 then y + 1 else y

private theorem calendar (y p : Int) (lo : 0 ≤ p) (hi : p < 12) :
    yr (yearAt y p) (monthOf p) = y ∧ idx (monthOf p) = p ∧
    1 ≤ monthOf p ∧ monthOf p ≤ 12 := by
  unfold yr yearAt idx monthOf
  repeat' first | omega | split

-- Match March offsets against conventional month lengths. Only February
-- depends on the year, and ends at the *next* March rather than offset 12.
private theorem span (y p : Int) (lo : 0 ≤ p) (hi : p < 12) :
    offset p + monthLength (yearAt y p) (monthOf p) =
      if p = 11 then start (y+1) - start y else offset (p+1) := by
  by_cases e : p = 11
  · subst p
    change 337 + (if leap (y+1) then (29:Int) else 28) = start (y+1) - start y
    rw [yearLength]; split <;> decide
  · have neq : monthOf p ≠ 2 := by unfold monthOf; split <;> omega
    rw [ite_eq_right e, monthLength, ite_eq_right neq]
    have all : ∀ i : Fin 11, let k : Int := i.val; let m := monthOf k
        offset k + (if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31) = offset (k+1) := by decide
    simpa only [Int.toNat_of_nonneg lo] using all ⟨p.toNat, by omega⟩

private theorem monthIndex (y r p : Int) (lo : 0 ≤ r) (hi : r < start (y+1) - start y)
    (hp : p = (5*r+2)/153) :
    0 ≤ p ∧ p < 12 ∧ offset p ≤ r ∧ r < offset p + monthLength (yearAt y p) (monthOf p) := by
  have lim : r < 366 := by rw [yearLength] at hi; split at hi <;> omega
  have a : 0 ≤ p := by omega
  have b : p < 12 := by omega
  refine ⟨a, b, by unfold offset; omega, ?_⟩
  rw [span y p a b]; split
  · exact hi
  · unfold offset; omega

private theorem march (y r : Int) (lo : 0 ≤ r) (hi : r < start (y+1) - start y) :
    let p := (5*r+2)/153
    let d := r - offset p + 1
    valid (yearAt y p) (monthOf p) d ∧
    days (yearAt y p) (monthOf p) d = start y + r - 719468 := by
  intro p d
  obtain ⟨a,b,c,f⟩ := monthIndex y r p lo hi rfl
  obtain ⟨u,v,g,h⟩ := calendar y p a b
  refine ⟨⟨g,h, by unfold d; omega, by unfold d; omega⟩, ?_⟩
  change start (yr (yearAt y p) (monthOf p)) + offset (idx (monthOf p)) + d - 719469 = _
  rw [u,v]; unfold d; omega

/-- Every ordinal yields an ordinary Gregorian date, and the reverse
    conversion recovers the same ordinal, even before year zero. -/
theorem days_civil (z : Int) : valid (civil z).1 (civil z).2.1 (civil z).2.2 ∧
    days (civil z).1 (civil z).2.1 (civil z).2.2 = z := by
  let n := (z + 719468) % 146097
  let q := (z + 719468) / 146097
  let y := yearOf n
  let r := n - (365*y + y/4 - y/100)
  have eq : z + 719468 = n + 146097*q := by unfold n q; omega
  obtain ⟨a,b,c,d⟩ := eraYear n (by unfold n; omega) (by unfold n; omega)
  have e : r = n - start y := by unfold r start; unfold y; omega
  have step : r < start (y+q*400+1) - start (y+q*400) := by
    rw [show y + q*400 + 1 = y + 1 + 400*q by omega, show y + q*400 = y + 400*q by omega,
        periodic, periodic]; unfold y at *; omega
  have good := march (y+q*400) r (by unfold y at *; omega) step
  have date : start (y+q*400) + r - 719468 = z := by
    rw [show y + q*400 = y + 400*q by omega, periodic]; omega
  rw [date] at good
  exact good

private theorem window (y m d : Int) (v : valid y m d) :
    let a := yr y m
    let z := days y m d + 719468
    start a ≤ z ∧ z < start (a+1) ∧ (5*(z - start a)+2)/153 = idx m := by
  intro a z
  let p := idx m
  obtain ⟨l,h,dl,dh⟩ := v
  have pc : 0 ≤ p ∧ p < 12 ∧ monthOf p = m ∧ yearAt a p = y := by
    unfold yearAt monthOf p idx a yr
    repeat' first | omega | split
  have len := span a p pc.1 pc.2.1
  rw [pc.2.2.2, pc.2.2.1] at len
  have lim := yearLength a
  have le : 365 ≤ start (a+1) - start a ∧ start (a+1) - start a ≤ 366 := by split at lim <;> omega
  have rel : z = start a + offset p + d - 1 := by
    change start a + offset p + d - 719469 + 719468 = _
    omega
  change _ ∧ _ ∧ _ = p
  unfold offset at rel len
  split at len <;> omega

private theorem ordered (a b : Int) (h : a ≤ b) : start a ≤ start b := by
  have u := Int.ediv_le_ediv (by decide : (0:Int) < 4) h
  have v := Int.ediv_le_ediv (by decide : (0:Int) < 400) h
  have w : a * 365 - a/100 ≤ b * 365 - b/100 := by omega
  unfold start; omega

private theorem unique (a b z : Int) (a₀ : start a ≤ z) (a₁ : z < start (a+1))
    (b₀ : start b ≤ z) (b₁ : z < start (b+1)) : a = b := by
  by_cases h : a < b
  · have := ordered (a+1) b h; omega
  · by_cases k : b < a
    · have := ordered (b+1) a k; omega
    · omega

/-- Both directions matter: a bijection with just a subset of dates
    could skip leap days or assign two legal dates the same ordinal. -/
theorem civil_days (y m d : Int) (v : valid y m d) : civil (days y m d) = (y,m,d) := by
  obtain ⟨ok,back⟩ := days_civil (days y m d)
  generalize civil (days y m d) = utc at *
  obtain ⟨u,n,e⟩ := utc
  change valid u n e at ok
  change days u n e = _ at back
  have left := window u n e ok
  simp only [back] at left
  have right := window y m d v
  have equal := unique (yr u n) (yr y m) (days y m d + 719468) left.1 left.2.1 right.1 right.2.1
  have id : idx n = idx m := by rw [←left.2.2, ←right.2.2, equal]
  have mn : n = m := by unfold idx at id; split at id <;> split at id <;> obtain ⟨_,_,_⟩ := ok <;> obtain ⟨_,_,_⟩ := v <;> omega
  subst n
  have uy : u = y := by unfold yr at equal; split at equal <;> omega
  subst u
  unfold days at back
  have ed : e = d := by omega
  rw [ed]

theorem epoch : days 1970 1 1 = 0 := by decide

structure Utc where
  year : Int
  month : Int
  day : Int
  hour : Int
  minute : Int
  second : Int
  millis : Int

def fromUnixMs (ms : Int) : Utc :=
  let sec := ms/1000
  let date := civil (sec/86400)
  let s := sec % 86400
  ⟨date.1, date.2.1, date.2.2, s/60/60, s/60%60, s%60, ms%1000⟩

def toUnixMs (dt : Utc) : Int :=
  days dt.year dt.month dt.day * 86400000 + dt.hour * 3600000 + dt.minute * 60000 + dt.second * 1000 + dt.millis

def clock (dt : Utc) :=
  0 ≤ dt.hour ∧ dt.hour < 24 ∧ 0 ≤ dt.minute ∧ dt.minute < 60 ∧
  0 ≤ dt.second ∧ dt.second < 60 ∧ 0 ≤ dt.millis ∧ dt.millis < 1000

def inI64 (n : Int) := -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807

-- The actual `traps_unless` predicate is about safe arithmetic, not a
-- validator. For example it need not reject April 31.
def safe (dt : Utc) :=
  -292275055 ≤ dt.year ∧ dt.year ≤ 292278994 ∧ 1 ≤ dt.month ∧ dt.month ≤ 12 ∧
  1 ≤ dt.day ∧ dt.day ≤ 31 ∧ clock dt ∧ inI64 (toUnixMs dt)

theorem splitMs (ms : Int) :
    let dt := fromUnixMs ms
    valid dt.year dt.month dt.day ∧ clock dt ∧ toUnixMs dt = ms := by
  have back := days_civil (ms / 1000 / 86400)
  refine ⟨back.1, ?_, ?_⟩
  · simp only [clock, fromUnixMs]; omega
  · simp only [toUnixMs, fromUnixMs, back.2]; omega

theorem joinMs (dt : Utc) (v : valid dt.year dt.month dt.day) (c : clock dt) :
    fromUnixMs (toUnixMs dt) = dt := by
  let z := days dt.year dt.month dt.day
  let n := toUnixMs dt
  have eq : n = z * 86400000 + dt.hour*3600000 + dt.minute*60000 + dt.second*1000 + dt.millis := rfl
  unfold clock at c
  have a : n/1000/86400 = z := by omega
  have b : n/1000%86400 = dt.hour*3600 + dt.minute*60 + dt.second := by omega
  change fromUnixMs n = _
  simp only [fromUnixMs, a, show civil z = _ from civil_days _ _ _ v, b,
    show (dt.hour*3600 + dt.minute*60 + dt.second) / 60 / 60 = dt.hour by omega,
    show (dt.hour*3600 + dt.minute*60 + dt.second) / 60 % 60 = dt.minute by omega,
    show (dt.hour*3600 + dt.minute*60 + dt.second) % 60 = dt.second by omega,
    show n%1000 = dt.millis by omega]

/-- For valid UTC inputs the precondition excludes exactly the timestamps
    outside the machine range, not the entire first and last year. -/
theorem safe_iff (dt : Utc) (v : valid dt.year dt.month dt.day) (c : clock dt) :
    safe dt ↔ inI64 (toUnixMs dt) := by
  refine ⟨fun h => h.2.2.2.2.2.2.2, fun h => ?_⟩
  have bounds : -106751991168 ≤ days dt.year dt.month dt.day ∧
      days dt.year dt.month dt.day ≤ 106751991167 := by
    unfold inI64 toUnixMs at h; unfold clock at c; omega
  have last : dt.day ≤ 31 := by
    have hl := v.2.2.2
    unfold monthLength at hl
    repeat' first | omega | split at hl
  refine ⟨?_, ?_, v.1, v.2.1, v.2.2.1, last, c, h⟩
  · have := (window _ _ _ v).2.1
    by_cases e : dt.year < -292275055
    · have u : yr dt.year dt.month + 1 ≤ -292275055 := by unfold yr; split <;> omega
      have upper := ordered _ _ u
      have : start (-292275055) < -106751991168 + 719468 := by decide
      omega
    · omega
  · by_cases e : 292278994 < dt.year
    · have low : start 292278994 + 306 ≤ days dt.year dt.month dt.day + 719468 := by
        by_cases early : dt.month ≤ 2
        · have u := ordered 292278994 (dt.year-1) (by omega)
          have d := v.2.2.1
          have m := v.1
          unfold days offset; rw [ite_eq_left early, ite_eq_right (by omega : ¬2 < dt.month)]; omega
        · have u := ordered (292278994+1) (yr dt.year dt.month) (by unfold yr; split <;> omega)
          have diff : start 292278994 + 306 < start (292278994+1) := by decide
          have := (window _ _ _ v).1
          omega
      have : 106751991167 + 719468 < start 292278994 + 306 := by decide
      omega
    · omega

theorem roundtrip (ms : Int) (h : inI64 ms) :
    safe (fromUnixMs ms) ∧ toUnixMs (fromUnixMs ms) = ms := by
  obtain ⟨v,c,back⟩ := splitMs ms
  exact ⟨(safe_iff _ v c).mpr (back.symm ▸ h), back⟩

end Xylem.Core.Date
