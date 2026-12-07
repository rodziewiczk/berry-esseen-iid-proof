module

public import BerryEsseen.Probability.CompactAttainment
public import BerryEsseen.Analysis.SupportScale

/-!
# The predecessor bound at support points

This proves the manuscript's `j:core:predecessor` for the actual maximizing
law. The predecessor estimate concerns the same marginal and its actual
`(n-1)`-fold product. The difference `A-C_n` retains its sign throughout;
there is no monotonicity assumption on the optimal constants.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- The fixed-index bound controls every actual raw closed probability.
No maximizing-law or continuity assumption is required. -/
theorem rawSumCDF_le_gaussian_add_of_optimalConstant_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (m : ℕ) (hm : 0 < m) (A : ℝ) (hA : optimalConstant m ≤ A) (T : ℝ) :
    rawSumCDF P m T ≤ gaussianCDF (T / Real.sqrt (m : ℝ)) +
      A * thirdAbsoluteMoment P / Real.sqrt (m : ℝ) := by
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hb := ((positiveCdfScore_le_normalizedScore P hP m (T / Real.sqrt (m : ℝ))).trans
    (normalizedScore_le_optimalConstant hP m)).trans hA
  simp only [Mixture.positiveCdfScore, closedCDF_normalizedSumLaw_raw P m hm] at hb
  change Real.sqrt (m : ℝ) / thirdAbsoluteMoment P *
    (rawSumCDF P m T - gaussianCDF (T / Real.sqrt (m : ℝ))) ≤ A at hb
  rw [div_mul_eq_mul_div, div_le_iff₀ hP.thirdAbsoluteMoment_pos] at hb
  have he : rawSumCDF P m T - gaussianCDF (T / Real.sqrt (m : ℝ)) ≤
      A * thirdAbsoluteMoment P / Real.sqrt (m : ℝ) :=
    (le_div_iff₀ hs).mpr (by nlinarith only [hb])
  linarith

/-- The Gaussian contribution in `j:core:predecessor`, with raw H and t. -/
def predecessorGaussianTerm (n : ℕ) (H t : ℝ) : ℝ :=
  (n : ℝ) * Real.sqrt (n : ℝ) *
    (gaussianCDF ((H-t) / Real.sqrt ((n-1 : ℕ) : ℝ)) -
      gaussianCDF (H / Real.sqrt (n : ℝ))) +
  (n : ℝ) * t * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) +
  H / 2 * (t ^ 2 - 1) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))

/-- A natural-index ratio identity; no approximation of the scale enters. -/
theorem supportScale_nat_eq_sqrt_div (n : ℕ) (hn : 1 < n) :
    supportScale (n : ℝ) = Real.sqrt (n : ℝ) / Real.sqrt ((n-1 : ℕ) : ℝ) := by
  unfold supportScale
  rw [Real.sqrt_div (Nat.cast_nonneg n), Nat.cast_sub (by omega), Nat.cast_one]

/-- Exact scalar rearrangement retaining the signed predecessor gap. -/
theorem contactExpression_predecessor_normalForm
    (n : ℕ) (hn : 1 < n) (H c rho beta F A t : ℝ)
    (hc : Real.sqrt (n : ℝ) * (F - gaussianCDF (H / Real.sqrt (n : ℝ))) = c * rho) :
    contactExpression n H c rho beta F
        (gaussianCDF ((H-t) / Real.sqrt ((n-1 : ℕ) : ℝ)) +
          A * rho / Real.sqrt ((n-1 : ℕ) : ℝ)) t =
      predecessorGaussianTerm n H t +
      c * (-|t| ^ 3 + 3 / 2 * rho * t ^ 2 + 3 * beta * t +
        rho * supportScaleExcess (n : ℝ)) +
      rho * supportScale (n : ℝ) * (n : ℝ) * (A-c) := by
  have hs : Real.sqrt (n : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n))).ne'
  have hp : Real.sqrt ((n-1 : ℕ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n-1))).ne'
  have hd : F - gaussianCDF (H / Real.sqrt (n : ℝ)) =
      c * rho / Real.sqrt (n : ℝ) := (eq_div_iff hs).mpr (by nlinarith only [hc])
  have hF : F = gaussianCDF (H / Real.sqrt (n : ℝ)) +
      c * rho / Real.sqrt (n : ℝ) := by linarith
  unfold contactExpression predecessorGaussianTerm supportScaleExcess
  rw [hF, supportScale_nat_eq_sqrt_div n hn]
  field_simp [hs, hp]
  ring

/-- At every point of an actual optimizer's closed support, substitute the
same marginal's predecessor bound into the equality contact condition. -/
theorem predecessor_contact_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 1 < n) (H A : ℝ)
    (hA : optimalConstant (n-1) ≤ A)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (t : ℝ) (ht : t ∈ (P : Measure ℝ).support) :
    0 ≤ predecessorGaussianTerm n H t +
      optimalConstant n * (-|t| ^ 3 + 3 / 2 * thirdAbsoluteMoment P * t ^ 2 +
        3 * signedSecondMoment P * t + thirdAbsoluteMoment P * supportScaleExcess (n : ℝ)) +
      thirdAbsoluteMoment P * supportScale (n : ℝ) * (n : ℝ) * (A - optimalConstant n) := by
  have hn0 : 0 < n := by omega
  have he := contactExpression_eq_zero_on_support_of_attains hP n hn0 H hmax t ht
  have hb := rawSumCDF_le_gaussian_add_of_optimalConstant_le hP (n-1) (by omega) A hA (H-t)
  have hm := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) by positivity)
  have hcontact : 0 ≤ contactExpression n H (optimalConstant n) (thirdAbsoluteMoment P)
      (signedSecondMoment P) (rawSumCDF P n H)
      (gaussianCDF ((H-t) / Real.sqrt ((n-1 : ℕ) : ℝ)) +
        A * thirdAbsoluteMoment P / Real.sqrt ((n-1 : ℕ) : ℝ)) t := by
    unfold contactExpression at he ⊢
    nlinarith only [he, hm]
  have hc : Real.sqrt (n : ℝ) *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) =
      optimalConstant n * thirdAbsoluteMoment P := by
    rw [div_mul_eq_mul_div, div_eq_iff hP.thirdAbsoluteMoment_pos.ne'] at hmax
    exact hmax
  rwa [contactExpression_predecessor_normalForm n hn H (optimalConstant n)
    (thirdAbsoluteMoment P) (signedSecondMoment P) (rawSumCDF P n H) A t hc] at hcontact

end BerryEsseen
