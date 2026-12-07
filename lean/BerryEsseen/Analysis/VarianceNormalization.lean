module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Positive variance scaling

These algebraic identities isolate the square-root and threshold arithmetic.
The probability module supplies the centering and variance identities from
the original marginal, rather than assuming them in the final application.
-/

@[expose] public section

noncomputable section

namespace BerryEsseen

/-- A positive scale normalizing variance `w` is its inverse square root. -/
theorem scale_eq_inv_sqrt {d w : ℝ} (hd : 0 < d) (hw : 0 < w)
    (hvar : d ^ 2 * w = 1) : d = (Real.sqrt w)⁻¹ := by
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hsq := Real.sq_sqrt hw.le
  have hprod : d * Real.sqrt w = 1 := by
    have hp : 0 ≤ d * Real.sqrt w := le_of_lt (mul_pos hd hs)
    nlinarith [sq_nonneg (d * Real.sqrt w - 1)]
  rw [inv_eq_one_div]
  apply (eq_div_iff (ne_of_gt hs)).2
  exact hprod

/-- Exact conversion from the original affine threshold to count coordinates.
The positive variance and sample size justify both square-root denominators. -/
theorem normalized_affine_threshold {a d p w : ℝ} (hd : 0 < d) (hw : 0 < w)
    (hmean : a = -d * p) (hvar : d ^ 2 * w = 1)
    (n : ℕ) (hn : 0 < n) (k u : ℝ) :
    ((n : ℝ) * a + d * (k + u)) / Real.sqrt (n : ℝ) =
      (k - (n : ℝ) * p + u) / Real.sqrt ((n : ℝ) * w) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn')
  have hsw : Real.sqrt w ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hw)
  rw [hmean, scale_eq_inv_sqrt hd hw hvar, Real.sqrt_mul hn'.le]
  field_simp
  ring

end BerryEsseen
