module

public import BerryEsseen.Analysis.WeightedContactMajorant
public import BerryEsseen.Probability.WeightedReplacementCDF
public import BerryEsseen.Probability.CompactMoments

/-!
# Weighted contact for the actual optimizer

Full support contact gives equality after weighting by X. Its polynomial
integral and its actual iid replacement-CDF integral have been independently
identified. Compactness supplies the fourth moment used here.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- The first truncated moment keeps the closed threshold atom. The only
optimizer premise is actual positive-score attainment. -/
theorem weighted_contact_identity_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    (∫ z in Iic (H / Real.sqrt (n : ℝ)), z ∂normalizedSumLaw P n) +
      gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) =
      -(thirdSignedMoment P * H * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))) /
        (2 * (n : ℝ)) + optimalConstant n * k1Moment P / (n : ℝ) := by
  have hc := (contactMajorant_spec_of_attains hP n hn H hmax).2
  have heq :
      (∫ x, x * contactMajorant n H (optimalConstant n) (thirdAbsoluteMoment P)
        (signedSecondMoment P) (rawSumCDF P n H) x ∂(P : Measure ℝ)) =
      ∫ x, x * rawSumCDF P (n-1) (H-x) ∂(P : Measure ℝ) := by
    apply integral_congr_ae
    filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with x hx
    rw [← hc x hx]
  rw [hP.integral_id_mul_contactMajorant
      (integrable_pow_of_attains hP n hn H hmax 4) n hn H (optimalConstant n) (rawSumCDF P n H),
    hP.integral_id_mul_replacementCDF n hn H] at heq
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hs0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  field_simp [hn0, hs0] at heq ⊢
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end BerryEsseen
