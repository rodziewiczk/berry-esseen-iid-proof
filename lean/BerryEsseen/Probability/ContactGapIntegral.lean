module

public import BerryEsseen.Probability.ReplacementTail
public import BerryEsseen.Probability.SupportGapCharge
public import BerryEsseen.Probability.SupportGapDefect
public import BerryEsseen.Analysis.ContactGapCalculus
public import BerryEsseen.Analysis.ContactMajorantIntegral

/-!
# The actual optimizer's contact-gap integral

This assembles the cubic contact majorant, the actual predecessor-sum measure,
and every bounded gap of the law's support. The contact equation and all
integrability and convergence premises are derived from actual attainment.
Neither a small-defect hypothesis nor a supplied gap identity is required.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

def contactGapIntegrand (P : ProbabilityMeasure ℝ) (n : ℕ) (H t : ℝ) : ℝ :=
  zeroBiasDensity P t *
    (contactMajorant n H (optimalConstant n) (thirdAbsoluteMoment P)
      (signedSecondMoment P) (rawSumCDF P n H) t - rawSumCDF P (n - 1) (H - t))

def contactGapIntegral (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) : ℝ :=
  ∫ t, contactGapIntegrand P n H t

/-- The manuscript's nonnegative half-open charge for this actual predecessor law. -/
def contactGapL (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) : ℝ :=
  supportGapL P (replacementTailMeasure P n H)

theorem StandardizedLaw.integrable_zeroBias_mul_replacementCDF
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (n : ℕ) (H : ℝ) :
    Integrable (fun t => zeroBiasDensity P t * rawSumCDF P (n - 1) (H - t)) := by
  apply hP.integral_zeroBiasDensity.1.mul_bdd
    (measurable_replacementCDF P n H).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (rawSumCDF_nonneg P (n - 1) (H - t))]
    exact rawSumCDF_le_one P (n - 1) (H - t)

theorem integrable_contactGapIntegrand_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    Integrable (contactGapIntegrand P n H) := by
  have hQ := hP.integrable_zeroBias_mul_contactMajorant
    (integrable_pow_of_attains hP n hn H hmax 4)
    (integrable_abs_pow_of_attains hP n hn H hmax 5)
    n H (optimalConstant n) (thirdAbsoluteMoment P) (signedSecondMoment P) (rawSumCDF P n H)
  apply (hQ.sub (hP.integrable_zeroBias_mul_replacementCDF n H)).congr
  exact Filter.Eventually.of_forall fun t => by dsimp [contactGapIntegrand]; ring

theorem summable_contactGapLCharge_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    Summable (supportGapLCharge P (replacementTailMeasure P n H)) :=
  hP.supportGapL_summable_of_isCompact_support
    (isCompact_support_of_attains hP n hn H hmax) _

theorem StandardizedLaw.contactGapL_nonneg {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) (H : ℝ) : 0 ≤ contactGapL P n H :=
  hP.supportGapL_nonneg _

/-- Positivity comes from the global contact majorant, not from a signed
polynomial bound applied separately to the gaps. -/
theorem contactGapIntegral_nonneg_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    0 ≤ contactGapIntegral P n H := by
  apply integral_nonneg
  intro t
  exact mul_nonneg (hP.zeroBiasDensity_nonneg t)
    (sub_nonneg.mpr ((contactMajorant_spec_of_attains hP n hn H hmax).1 t))

/-- One-gap formula, retaining the actual half-open predecessor-sum charge.
Only the contact equality at the right endpoint is needed for this step. -/
theorem contact_gap_integral_on_gap (P : ProbabilityMeasure ℝ)
    (n : ℕ) (hn : 0 < n) (H c rho beta F : ℝ) (g : BoundedSupportGap P)
    (hc : contactMajorant n H c rho beta F g.right =
      rawSumCDF P (n - 1) (H - g.right)) :
    zeroBiasDensity P g.right *
      (∫ t in g.left..g.right,
        contactMajorant n H c rho beta F t - rawSumCDF P (n - 1) (H - t)) =
      (((n : ℝ) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) + 3*c*beta) /
        ((n : ℝ) * Real.sqrt (n : ℝ)) / 2) * (boundedSupportGaps P).charge g +
      ((H * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) + 3*c*rho) /
        ((n : ℝ) * Real.sqrt (n : ℝ))) * (boundedSupportGaps P).charge1 g -
      (3*c / ((n : ℝ) * Real.sqrt (n : ℝ))) * (boundedSupportGaps P).charge2 g -
      supportGapLCharge P (replacementTailMeasure P n H) g := by
  have hsplit : (fun t => contactMajorant n H c rho beta F t -
      rawSumCDF P (n - 1) (H - t)) =
      (fun t => (contactMajorant n H c rho beta F t - contactMajorant n H c rho beta F g.right) -
        (rawSumCDF P (n - 1) (H - t) - rawSumCDF P (n - 1) (H - g.right))) := by
    funext t
    rw [hc]
    ring
  rw [hsplit, intervalIntegral.integral_sub
    (f := fun t => contactMajorant n H c rho beta F t -
      contactMajorant n H c rho beta F g.right)
    (g := fun t => rawSumCDF P (n - 1) (H - t) - rawSumCDF P (n - 1) (H - g.right))
    (((continuous_contactMajorant n H c rho beta F).sub continuous_const).intervalIntegrable
      g.left g.right)
    ((intervalIntegrable_replacementCDF P n H g.left g.right).sub
      (continuous_const.intervalIntegrable g.left g.right)),
    integral_contactMajorant_sub_endpoint n hn H c rho beta F,
    integral_replacementCDF_sub_endpoint P n H g.left_lt_right.le]
  simp only [GapFamily.charge, GapFamily.charge1, GapFamily.charge2,
    GapFamily.tau, boundedSupportGaps, supportGapLCharge]
  ring

/-- The complete `j:core:contact-gap-integral` identity for an actual attaining
law. Compactness, full support contact, moments, and all infinite sums have
been established by the preceding theorems. -/
theorem contact_gap_integral_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    contactGapIntegral P n H =
      gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) * supportGapJ P /
        (2 * Real.sqrt (n : ℝ)) +
      (3 * optimalConstant n * signedSecondMoment P * supportGapJ P / 2 +
        (H * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) +
          3 * optimalConstant n * thirdAbsoluteMoment P) * supportGapJ1 P -
        3 * optimalConstant n * supportGapJ2 P) /
          ((n : ℝ) * Real.sqrt (n : ℝ)) - contactGapL P n H := by
  let G := boundedSupportGaps P
  let phi := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
  let a := ((n : ℝ) * phi + 3 * optimalConstant n * signedSecondMoment P) /
    ((n : ℝ) * Real.sqrt (n : ℝ)) / 2
  let b := (H * phi + 3 * optimalConstant n * thirdAbsoluteMoment P) /
    ((n : ℝ) * Real.sqrt (n : ℝ))
  let k := 3 * optimalConstant n / ((n : ℝ) * Real.sqrt (n : ℝ))
  have h4 := integrable_pow_of_attains hP n hn H hmax 4
  have h5 := integrable_abs_pow_of_attains hP n hn H hmax 5
  have hs := ((((G.summable_charge hP).hasSum.mul_left a).add
    ((G.summable_charge1 hP h4).hasSum.mul_left b)).sub
    ((G.summable_charge2 hP h5).hasSum.mul_left k)).sub
    (summable_contactGapLCharge_of_attains hP n hn H hmax).hasSum
  have hc := (contactMajorant_spec_of_attains hP n hn H hmax).2
  have hA := hP.hasSum_integral_zeroBias_mul_supportGaps
    (integrable_contactGapIntegrand_of_attains hP n hn H hmax)
    (fun t ht => sub_eq_zero.mpr (hc t ht).symm)
  have heq : contactGapIntegral P n H =
      a * supportGapJ P + b * supportGapJ1 P - k * supportGapJ2 P - contactGapL P n H := by
    apply HasSum.unique hA
    apply hs.congr_fun
    intro g
    exact (contact_gap_integral_on_gap P n hn H (optimalConstant n)
      (thirdAbsoluteMoment P) (signedSecondMoment P) (rawSumCDF P n H) g
      (hc g.right g.right_mem).symm)
  rw [heq]
  dsimp [a, b, k, phi]
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hs0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  field_simp [hn0, hs0]
  ring

/-- Direct evaluation of the polynomial part for the same actual optimizer.
Identifying the remaining integral with the exchangeable truncated-sum moment
is a separate step toward conservation. -/
theorem contactGapIntegral_eq_direct_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    contactGapIntegral P n H = rawSumCDF P n H -
      thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) /
        (2 * Real.sqrt (n : ℝ)) +
      (H * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) * (3 - fourthMoment P) / 6 +
        optimalConstant n * kqMoment P) / ((n : ℝ) * Real.sqrt (n : ℝ)) -
      ∫ t, zeroBiasDensity P t * rawSumCDF P (n - 1) (H - t) := by
  have h4 := integrable_pow_of_attains hP n hn H hmax 4
  have h5 := integrable_abs_pow_of_attains hP n hn H hmax 5
  unfold contactGapIntegral contactGapIntegrand
  simp_rw [mul_sub]
  rw [integral_sub
    (hP.integrable_zeroBias_mul_contactMajorant h4 h5 n H (optimalConstant n)
      (thirdAbsoluteMoment P) (signedSecondMoment P) (rawSumCDF P n H))
    (hP.integrable_zeroBias_mul_replacementCDF n H),
    hP.integral_zeroBias_mul_contactMajorant h4 h5 n hn H (optimalConstant n) (rawSumCDF P n H)]
  ring

end BerryEsseen
