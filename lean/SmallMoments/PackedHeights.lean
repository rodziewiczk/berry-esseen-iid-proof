module

public import SmallMoments.PackedBernstein
public import SmallMoments.CompactRows

/-! Each digit is an earlier CDF height plus a fixed origin. The digits
run in decreasing threshold order because conditioning uses h-i.
The integer encoding is a candidate. Every digit must pass checkHeight. -/

@[expose] public section
namespace Sharp.SmallMoments.Compact
open Digits

def origin : ℤ := 1000000
def heightLimit : ℤ := 2000000

/-- On the interior of the first step the observation is strictly above
the left endpoint. The two atoms at the support endpoints are handled
separately by the original closed-CDF test. -/
def prior (prev : ℤ → ℤ) (m : ℕ) (x : ℤ) : ℤ :=
  if m = 0 then (if 0 < x then unit else 0) else prev x

theorem prior_eq (prev : ℤ → ℤ) (m : ℕ) (h d c r i : ℤ) :
    prior prev m (h-i) = (heights prev m h d c r).interior i := by
  simp only [prior, heights, sub_pos]

structure HeightCode where
  top : ℤ
  length : ℕ
  value : ℕ

/-- Construct a candidate literal at elaboration time. No theorem below
depends on the implementation of this function. -/
def encode (prev : ℤ → ℤ) (m : ℕ) (top : ℤ) (length : ℕ) : ℕ :=
  (List.range length).foldr (fun (i : ℕ) acc =>
    (acc <<< 128) + (prior prev m (top-i)+origin).toNat) 0

namespace HeightCode

def checkHeight (a : HeightCode) (prev : ℤ → ℤ) (m i : ℕ) : Bool :=
  let v := digit a.value i
  decide (v = prior prev m (a.top-i)+origin ∧ |v| ≤ heightLimit)

def Valid (a : HeightCode) (prev : ℤ → ℤ) (m : ℕ) : Prop :=
  ∀ i < a.length, a.checkHeight prev m i = true

/-- Break the audit of a long literal into independent finite intervals. -/
def checkRange (a : HeightCode) (prev : ℤ → ℤ) (m : ℕ) : ℕ → ℕ → Bool
  | 0, i => decide (a.length ≤ i) || a.checkHeight prev m i
  | k+1, i => a.checkRange prev m k i && a.checkRange prev m k (i+2^k)

theorem joinRange {a : HeightCode} {prev : ℤ → ℤ} {m k i : ℕ}
    (left : a.checkRange prev m k i) (right : a.checkRange prev m k (i+2^k)) :
    a.checkRange prev m (k+1) i = true := Bool.and_eq_true_iff.mpr ⟨left,right⟩

theorem valid_of_checkRange {a : HeightCode} {prev : ℤ → ℤ} {m k : ℕ}
    (length : a.length ≤ 2^k) (pass : a.checkRange prev m k 0) : a.Valid prev m := by
  intro i hi
  suffices ∀ (n start : ℕ), a.checkRange prev m n start → start ≤ i → i < start+2^n →
      a.checkHeight prev m i = true from this k 0 pass (by omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro start h lo up
    have : i = start := by simp only [pow_zero] at up; omega
    subst start
    simpa only [checkRange, decide_eq_false hi.not_ge, Bool.false_or] using h
  | succ n ih =>
    intro start h lo up
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    rw [pow_succ] at up
    by_cases lower : i < start+2^n
    · exact ih start left lo lower
    · exact ih (start+2^n) right (by omega) (by omega)

/-- The price required by the original integer row test. -/
def checkSide (a : HeightCode) (p : IntCubic) (h d u pay l : ℤ) : Bool :=
  let n := (4*d).toNat
  let start := a.top-h+l
  let factor := 3*d^3
  let offset := factor*((u+origin)*momentUnit-pay)
  decide (0 ≤ start ∧ start.toNat + n ≤ a.length) &&
    p.checkUnits l n momentUnit offset (factor*momentUnit) heightLimit
      (slice a.value start.toNat n)

theorem checkSide_sound {a : HeightCode} {prev : ℤ → ℤ} {m fuel : ℕ}
    (valid : a.Valid prev m) {p : IntCubic} {h d u pay l : ℤ}
    (pos : 0 < d) (size : 4*d ≤ (2:ℤ)^fuel) (ok : a.checkSide p h d u pay l) :
    p.covers momentUnit (fun i => 3*d^3*((prior prev m (h-i)-u)*momentUnit+pay))
      fuel l (l+4*d) = true := by
  obtain ⟨range,checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨nonneg,fits⟩ := of_decide_eq_true range
  let start := (a.top-h+l).toNat
  let n := (4*d).toNat
  have height (j : ℕ) (hj : j < n) :
      digit a.value (start+j) = prior prev m (h-(l+j))+origin ∧
      |digit a.value (start+j)| ≤ heightLimit := by
    have good := of_decide_eq_true (valid (start+j) (by omega))
    have same : a.top-(↑(start+j):ℤ) = h-(l+j) := by omega
    rwa [same] at good
  rw [slice_eq] at checked
  apply p.covers_of_units momentUnit _ fuel (by omega) (by omega)
  intro i hlo hhi
  let j := (i-l).toNat
  have hj : j < n := by omega
  have eq : l+(j:ℤ) = i := by omega
  have price := IntCubic.checkUnits_sound (fun k hk => (height k hk).2) checked j hj
  rw [(height j hj).1, eq] at price
  linarith only [price]

end HeightCode
end Sharp.SmallMoments.Compact
