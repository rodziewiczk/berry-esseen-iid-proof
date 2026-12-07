module

public import BerryEsseen.Probability.TruncatedSumMoments
public import BerryEsseen.Probability.RawSumCDFMeasure

/-!
# Exact truncated payoff identity

The Gaussian first and quadratic truncated moments are evaluated by ordinary
improper integration. The actual iid sum's first and second moments are
derived from standardization and independence before applying the payoff
algebra. Closed thresholds are retained throughout.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

namespace BerryEsseen

theorem integral_standardGaussian_Iic_eq (z : ℝ) (f : ℝ → ℝ) :
    (∫ x in Iic z, f x ∂(standardGaussian : Measure ℝ)) =
      ∫ x in Iic z, f x * gaussianPDFReal 0 1 x := by
  rw [← integral_indicator measurableSet_Iic]
  change (∫ x, (Iic z).indicator f x ∂gaussianReal 0 1) = _
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
    ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ Iic z
    · simp only [Set.indicator_of_mem hx, smul_eq_mul]; ring
    · simp only [Set.indicator_of_notMem hx, smul_eq_mul, mul_zero]

theorem integral_id_standardGaussian_Iic (z : ℝ) :
    (∫ x in Iic z, x ∂(standardGaussian : Measure ℝ)) =
      -gaussianPDFReal 0 1 z := by
  rw [integral_standardGaussian_Iic_eq]
  have hi : Integrable (fun x : ℝ => x * gaussianPDFReal 0 1 x) := by
    simpa using integrable_pow_mul_gaussianPDFReal 1
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => -gaussianPDFReal 0 1 x)
      (x * gaussianPDFReal 0 1 x) x := by
    convert (hasDerivAt_gaussianPDFReal_std x).neg using 1
    unfold gaussianDensityD1
    ring
  have hb : Tendsto (fun x : ℝ => -gaussianPDFReal 0 1 x) atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := z)
      (fun x _ => hd x) hi.integrableOn (integrable_gaussianPDFReal 0 1).neg.integrableOn
  simpa using integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => hd x) hi.integrableOn hb

theorem integral_truncatedQuadratic_standardGaussian (z : ℝ) :
    (∫ x in Iic z, x^2-z*x ∂(standardGaussian : Measure ℝ)) = gaussianCDF z := by
  rw [integral_standardGaussian_Iic_eq]
  have hi1 : Integrable (fun x : ℝ => x * gaussianPDFReal 0 1 x) := by
    simpa using integrable_pow_mul_gaussianPDFReal 1
  have hi2 := integrable_pow_mul_gaussianPDFReal 2
  have hi0 := integrable_gaussianPDFReal 0 1
  have hid : Integrable (fun x : ℝ => (x^2-1)*gaussianPDFReal 0 1 x) := by
    apply (hi2.sub hi0).congr
    exact Filter.Eventually.of_forall fun x => by dsimp; ring
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => -(x * gaussianPDFReal 0 1 x))
      ((x^2-1)*gaussianPDFReal 0 1 x) x := by
    convert ((hasDerivAt_id' x).mul (hasDerivAt_gaussianPDFReal_std x)).neg using 1
    unfold gaussianDensityD1
    ring
  have hb : Tendsto (fun x : ℝ => -(x * gaussianPDFReal 0 1 x)) atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := z)
      (fun x _ => hd x) hid.integrableOn hi1.neg.integrableOn
  have he := integral_Iic_of_hasDerivAt_of_tendsto' (a := z) (fun x _ => hd x) hid.integrableOn hb
  have hm := integral_id_standardGaussian_Iic z
  rw [integral_standardGaussian_Iic_eq] at hm
  have heq : (fun x : ℝ => (x^2-z*x)*gaussianPDFReal 0 1 x) =
      fun x => (x^2-1)*gaussianPDFReal 0 1 x + gaussianPDFReal 0 1 x -
        z*(x*gaussianPDFReal 0 1 x) := by funext x; ring
  have hsum : Integrable (fun x : ℝ => (x^2-1)*gaussianPDFReal 0 1 x + gaussianPDFReal 0 1 x) := by
    apply (hid.add hi0).congr
    exact Filter.Eventually.of_forall fun x => rfl
  rw [heq, integral_sub (f := fun x => (x^2-1)*gaussianPDFReal 0 1 x + gaussianPDFReal 0 1 x)
    (g := fun x => z*(x*gaussianPDFReal 0 1 x)) hsum.integrableOn (hi1.const_mul z).integrableOn,
    integral_add (f := fun x => (x^2-1)*gaussianPDFReal 0 1 x) (g := gaussianPDFReal 0 1) hid.integrableOn hi0.integrableOn, integral_const_mul, hm, he,
    ← gaussianCDF_eq_integral]
  ring

/-- Algebra of the signed quadratic payoff under an actual centered,
unit-second-moment probability measure. -/
theorem integral_signedQuadPayoff_eq_truncated {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ => x^2) μ)
    (hmean : (∫ x : ℝ, x ∂μ) = 0) (hsq : (∫ x : ℝ, x^2 ∂μ) = 1) (z : ℝ) :
    (∫ x, signedQuadPayoff z x ∂μ) = 1+z^2 - 2 *
      ((∫ x in Iic z, x^2-z*x ∂μ) - z*(∫ x in Iic z, x ∂μ) +
        z^2*μ.real (Iic z)) := by
  have h1 := integrable_id_of_integrable_sq h2
  have hz := integrable_sub_sq_of_integrable_sq h2 z
  have heq (x : ℝ) : signedQuadPayoff z x = (x-z)^2 -
      2*(Iic z).indicator (fun x => (x-z)^2) x := by
    by_cases hx : x ∈ Iic z
    · rw [Set.indicator_of_mem hx, signedQuadPayoff, abs_of_nonpos (sub_nonpos.mpr hx)]
      ring
    · rw [Set.indicator_of_notMem hx, signedQuadPayoff,
        abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx))]
      ring
  simp_rw [heq]
  rw [integral_sub hz ((hz.indicator measurableSet_Iic).const_mul 2), integral_const_mul,
    integral_indicator measurableSet_Iic]
  have hs : (∫ x : ℝ, (x-z)^2 ∂μ) = 1+z^2 := by
    have heq : (fun x : ℝ => (x-z)^2) = fun x => x^2-(2*z)*x+z^2 := by funext x; ring
    rw [heq, integral_add (f := fun x => x^2-(2*z)*x) (g := fun _ => z^2) (h2.sub (h1.const_mul (2*z))) (integrable_const _),
      integral_sub (f := fun x => x^2) (g := fun x => (2*z)*x) h2 (h1.const_mul (2*z)), integral_const_mul, hmean, hsq, integral_const]
    simp
  have ht : (∫ x in Iic z, (x-z)^2 ∂μ) =
      (∫ x in Iic z, x^2-z*x ∂μ) - z*(∫ x in Iic z, x ∂μ) + z^2*μ.real (Iic z) := by
    have heq : (fun x : ℝ => (x-z)^2) = fun x => (x^2-z*x)-z*x+z^2 := by funext x; ring
    have hp : Integrable (fun x : ℝ => (x^2-z*x)-z*x) (μ.restrict (Iic z)) := by
      apply ((h2.sub (h1.const_mul z)).sub (h1.const_mul z)).integrableOn.congr
      exact Filter.Eventually.of_forall fun x => rfl
    have hq : Integrable (fun x : ℝ => x^2-z*x) μ := by
      apply (h2.sub (h1.const_mul z)).congr
      exact Filter.Eventually.of_forall fun x => rfl
    rw [heq, integral_add (f := fun x => (x^2-z*x)-z*x) (g := fun _ => z^2) hp
      (integrable_const _), integral_sub (μ := μ.restrict (Iic z)) (f := fun x => x^2-z*x) (g := fun x => z*x) hq.integrableOn
      (h1.const_mul z).integrableOn, integral_const_mul, setIntegral_const]
    simp only [smul_eq_mul]
    ring
  rw [hs, ht]

/-- The exact actual-law payoff relation used in conservation. Mean zero,
unit second moment and all integrability premises are proved for the iid sum;
no supplied moment or payoff identity is assumed. -/
theorem truncated_moment_payoff_identity {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) (hn : 0 < n) (H : ℝ) :
    (∫ x in Iic (H / Real.sqrt (n : ℝ)),
      x^2-(H / Real.sqrt (n : ℝ))*x ∂normalizedSumLaw P n) -
        gaussianCDF (H / Real.sqrt (n : ℝ)) =
      -smoothPayoffError P n H / 2 -
      thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) /
        (3 * Real.sqrt (n : ℝ)) +
      (H / Real.sqrt (n : ℝ)) *
        ((∫ x in Iic (H / Real.sqrt (n : ℝ)), x ∂normalizedSumLaw P n) +
          gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))) -
      (H / Real.sqrt (n : ℝ))^2 *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) := by
  have hF : (normalizedSumLaw P n).real (Iic (H / Real.sqrt (n : ℝ))) =
      rawSumCDF P n H := closedCDF_normalizedSumLaw_raw P n hn H
  have hq := integral_signedQuadPayoff_eq_truncated
    (integrable_sq_normalizedSumLaw hP n) (integral_id_normalizedSumLaw hP n)
    (integral_sq_normalizedSumLaw hP n hn) (H / Real.sqrt (n : ℝ))
  rw [hF] at hq
  have hg := integral_signedQuadPayoff_eq_truncated standardGaussian_standardized.integrable_sq
    standardGaussian_standardized.mean_zero standardGaussian_standardized.second_moment_one
    (H / Real.sqrt (n : ℝ))
  rw [integral_truncatedQuadratic_standardGaussian, integral_id_standardGaussian_Iic] at hg
  change (∫ x, signedQuadPayoff (H / Real.sqrt (n : ℝ)) x ∂(standardGaussian : Measure ℝ)) =
    1+(H / Real.sqrt (n : ℝ))^2 - 2 *
      (gaussianCDF (H / Real.sqrt (n : ℝ)) - (H / Real.sqrt (n : ℝ)) *
        (-gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))) +
        (H / Real.sqrt (n : ℝ))^2 * gaussianCDF (H / Real.sqrt (n : ℝ))) at hg
  dsimp only [smoothPayoffError]
  rw [hq, hg]
  ring

end BerryEsseen
