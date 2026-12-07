module

public import BerryEsseen.Certificates.FourierIntervalBounds

/-!
# A one-sided fixed-point exponential

For nonnegative input, the fourth-degree Taylor polynomial lies below the
positive exponential. Its reciprocal at one 128th of the input gives a
one-sided bound for the negative exponential. Seven upward-rounded squarings
recover the original argument. The only general-denominator division is the
initial rounding of the exact reciprocal polynomial.
-/

@[expose] public section
namespace BerryEsseen

def compactExpInputScale := 128 * prawitzGridScale

/-- Exact reciprocal of the fourth-degree Taylor polynomial at
`v / (128 * prawitzGridScale)`. Horner evaluation uses integers throughout. -/
def compactReciprocalTaylor (v : Nat) : URat :=
  let d := compactExpInputScale
  let c := 24*d^4
  ⟨c,c + v*(24*d^3 + v*(12*d^2 + v*(4*d + v)))⟩

def compactSquareUp : Nat → Nat → Nat
  | 0, m => m
  | k+1, m =>
    let s := compactSquareUp k m
    scaleCeil (s*s)

def compactExpMag (v : Nat) : SInt :=
  ⟨false, compactSquareUp 7 (DInterval.ofURat (compactReciprocalTaylor v)).hi.mag⟩

private theorem sint_pos_value (m : Nat) :
    (⟨false,m⟩ : SInt).toReal = (m : ℝ)/(prawitzGridScale : ℝ) := by
  simp [SInt.toReal,SInt.toInt]

private theorem reciprocalTaylor_sound (v : Nat) :
    Real.exp (-((v : ℝ)/(compactExpInputScale : ℝ))) ≤ (compactReciprocalTaylor v).toReal := by
  let z := (v : ℝ)/(compactExpInputScale : ℝ)
  have hd : 0 < compactExpInputScale := by decide
  have hd' : (0 : ℝ) < compactExpInputScale := by exact_mod_cast hd
  have hz : 0 ≤ z := by positivity
  have h := Real.sum_le_exp_of_nonneg hz 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hp : 0 < 1+z+z^2/2+z^3/6+z^4/24 := by positivity
  have hh : 1+z+z^2/2+z^3/6+z^4/24 ≤ Real.exp z := by linarith only [h]
  have he := one_div_le_one_div_of_le hp hh
  change Real.exp (-z) ≤ _
  rw [Real.exp_neg,← one_div]
  apply he.trans_eq
  unfold compactReciprocalTaylor URat.toReal z
  dsimp only
  push_cast
  field_simp (discharger := positivity)
  ring

private theorem reciprocalTaylor_valid (v : Nat) : (compactReciprocalTaylor v).valid = true := by
  have hd : 0 < compactExpInputScale := by decide
  apply Nat.ble_eq.mpr
  change 0 < 24*compactExpInputScale^4 + _
  positivity

private theorem squareUp_sound (k m : Nat) {x : ℝ} (hx : 0 ≤ x)
    (hb : x ≤ (⟨false,m⟩ : SInt).toReal) :
    x^(2^k) ≤ (⟨false,compactSquareUp k m⟩ : SInt).toReal := by
  induction k with
  | zero => simpa [compactSquareUp] using hb
  | succ k ih =>
    let s : SInt := ⟨false,compactSquareUp k m⟩
    have hs : (⟨s,s⟩ : DInterval).mem s.toReal := ⟨le_rfl,le_rfl⟩
    have hp := (DInterval.mem_sq hs).2
    rw [pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg hx _) ih 2).trans hp

theorem compactExpMag_sound (v : Nat) :
    Real.exp (-(⟨false,v⟩ : SInt).toReal) ≤ (compactExpMag v).toReal := by
  let z := (v : ℝ)/(compactExpInputScale : ℝ)
  have h0 := reciprocalTaylor_sound v
  have hh := (DInterval.mem_ofURat (reciprocalTaylor_valid v)).2
  have h := squareUp_sound 7 _ (Real.exp_pos (-z)).le (h0.trans hh)
  apply le_trans _ h
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  rw [sint_pos_value]
  dsimp [z,compactExpInputScale]
  push_cast
  ring

def compactFastExpUpper (x : DInterval) : SInt :=
  if x.lo.neg then (DInterval.ofNat 1).hi else compactExpMag x.lo.mag

theorem compactFastExpUpper_sound {x : DInterval} {u : ℝ} (hx : x.mem u) (hu : 0 ≤ u) :
    Real.exp (-u) ≤ (compactFastExpUpper x).toReal := by
  unfold compactFastExpUpper
  split
  next =>
    simpa [DInterval.toReal_ofNat_hi] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  next hg =>
    have he : x.lo = ⟨false,x.lo.mag⟩ := by
      cases hl : x.lo with
      | mk n v => cases n <;> simp_all
    exact (Real.exp_le_exp.mpr (neg_le_neg hx.1)).trans (by
      simpa only [← he] using compactExpMag_sound x.lo.mag)

end BerryEsseen
