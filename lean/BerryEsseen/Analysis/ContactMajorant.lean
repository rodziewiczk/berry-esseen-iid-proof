module

public import BerryEsseen.Analysis.ContactCalculus

/-!
# The cubic contact majorant

This is the manuscript's Q, with its constant and signed linear coefficient
retained. The contact inequality is exactly the pointwise majorant inequality
after division by the positive number n sqrt(n).
-/

@[expose] public section
noncomputable section

open ProbabilityTheory

namespace BerryEsseen

def contactMajorant (n : ℕ) (H c rho beta F y : ℝ) : ℝ :=
  F + (H * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) + c * rho) /
      (2 * (n : ℝ) * Real.sqrt (n : ℝ)) -
    ((n : ℝ) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) + 3 * c * beta) /
      ((n : ℝ) * Real.sqrt (n : ℝ)) * y -
    (H * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) + 3 * c * rho) /
      (2 * (n : ℝ) * Real.sqrt (n : ℝ)) * y ^ 2 +
    c / ((n : ℝ) * Real.sqrt (n : ℝ)) * |y| ^ 3

theorem contactExpression_eq_mul_sub_majorant (n : ℕ) (hn : 0 < n)
    (H c rho beta F h y : ℝ) :
    contactExpression n H c rho beta F h y =
      (n : ℝ) * Real.sqrt (n : ℝ) * (h - contactMajorant n H c rho beta F y) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  unfold contactExpression contactMajorant
  field_simp [hn0, hs]
  ring

theorem contactExpression_nonpos_iff_majorant (n : ℕ) (hn : 0 < n)
    (H c rho beta F h y : ℝ) :
    contactExpression n H c rho beta F h y ≤ 0 ↔ h ≤ contactMajorant n H c rho beta F y := by
  rw [contactExpression_eq_mul_sub_majorant n hn]
  have hs : 0 < (n : ℝ) * Real.sqrt (n : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hn) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  simpa only [mul_zero, sub_nonpos] using
    (mul_le_mul_iff_right₀ hs : _ * (h - contactMajorant n H c rho beta F y) ≤ _ * 0 ↔ _ ≤ _)

theorem contactExpression_zero_iff_majorant (n : ℕ) (hn : 0 < n)
    (H c rho beta F h y : ℝ) :
    contactExpression n H c rho beta F h y = 0 ↔ h = contactMajorant n H c rho beta F y := by
  rw [contactExpression_eq_mul_sub_majorant n hn]
  have hs : (n : ℝ) * Real.sqrt (n : ℝ) ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr hn) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).ne'
  rw [mul_eq_zero, or_iff_right hs, sub_eq_zero]

/-- The scaled form used by the finite calculations. The score identity is
explicit, rather than silently replacing c*rho by sqrt(n)*D0. -/
theorem contactMajorant_scaled (n : ℕ) (hn : 0 < n)
    (H c rho beta F y : ℝ)
    (hc : c * rho = Real.sqrt (n : ℝ) *
      (F - gaussianCDF (H / Real.sqrt (n : ℝ)))) :
    (n : ℝ) * contactMajorant n H c rho beta F y =
      c / Real.sqrt (n : ℝ) * |y| ^ 3 -
      ((H / Real.sqrt (n : ℝ)) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) +
        3 * (F - gaussianCDF (H / Real.sqrt (n : ℝ)))) / 2 * y ^ 2 -
      (Real.sqrt (n : ℝ) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) +
        3 * (c / Real.sqrt (n : ℝ)) * beta) * y + (n : ℝ) * F +
      ((H / Real.sqrt (n : ℝ)) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) +
        (F - gaussianCDF (H / Real.sqrt (n : ℝ)))) / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  unfold contactMajorant
  rw [show 3 * c * rho = 3 * (c * rho) by ring, hc]
  field_simp [hn0, hs]
  rw [hsq]
  ring

end BerryEsseen
