module

public import BerryEsseen.Analysis.RadialPricingAndKBounds

/-!
# A fourth-moment cap that retains the third-moment defect

The radial measure has mass `rho - 1`. Bounding its fourth-moment kernel
on the actual support gives a cap tending to `1` as `rho` tends to `1`.
This uses bounded support, but no central gap or phase-sign license.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- The fourth-moment radial kernel is increasing on the nonnegative ray.
The proof clears positive denominators and factors the difference. -/
theorem radialFourthRatio_le {t R : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    (t + 1) ^ 2 / (t + 1 / 2) ≤ (R + 1) ^ 2 / (R + 1 / 2) := by
  have hR : 0 ≤ R := ht.trans htR
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hfactor : 0 ≤ (R - t) * (R * t + (R + t) / 2) :=
    mul_nonneg (sub_nonneg.mpr htR) (by positivity)
  nlinarith only [hfactor]

/-- A fourth-moment cap for the same actual law as the support and rho.
Bounded support supplies genuine fourth integrability internally. -/
theorem StandardizedLaw.fourthMoment_le_radial {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {R : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) :
    fourthMoment P ≤
      1 + ((R + 1) ^ 2 / (R + 1 / 2)) * (thirdAbsoluteMoment P - 1) := by
  have h4 := integrable_fourth_of_ae_abs_le hR
  have hint := (hP.integrable_radialPricingDensity.const_mul
    ((R + 1) ^ 2 / (R + 1 / 2)))
  have hbound : (∫ x : ℝ, ((|x| + 1) ^ 2 / (|x| + 1 / 2)) *
      radialPricingDensity x ∂(P : Measure ℝ)) ≤
      ∫ x : ℝ, ((R + 1) ^ 2 / (R + 1 / 2)) * radialPricingDensity x ∂(P : Measure ℝ) := by
    refine integral_mono_of_nonneg ?_ hint ?_
    · exact Filter.Eventually.of_forall fun x => mul_nonneg
        (div_nonneg (sq_nonneg _) (by positivity))
        (radialPricingDensity_nonneg x)
    · filter_upwards [hR] with x hx
      exact mul_le_mul_of_nonneg_right (radialFourthRatio_le (abs_nonneg x) hx)
        (radialPricingDensity_nonneg x)
  rw [← hP.fourthMoment_sub_one_eq_radial_integral h4, integral_const_mul,
    hP.integral_radialPricingDensity] at hbound
  linarith

/-- An exact coarse cap under the proposed radius-3.84 and rho-1.85 inputs.
Those numerical inputs remain hypotheses; this theorem does not acquire them. -/
theorem StandardizedLaw.fourthMoment_le_radial_384 {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (96 / 25 : ℝ))
    (hrho : thirdAbsoluteMoment P ≤ 37 / 20) :
    fourthMoment P ≤ 303147 / 54250 := by
  have h := hP.fourthMoment_le_radial hR
  norm_num at h
  linarith

end BerryEsseen
