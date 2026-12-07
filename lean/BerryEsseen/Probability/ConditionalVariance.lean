module

public import BerryEsseen.Probability.CanonicalComparison
public import BerryEsseen.Probability.PartitionSecondMoments

/-!
# The common marginal's variance budget

The noises are the actual sign-conditional laws. Their mixture weights,
conditional centers and scale all come from the same standardized marginal.
First moments give `a = -d p`; second moments give
`d² (pq + q E U₀² + p E U₁²) = 1`. No bounded support or fourth moment is
assumed: finite second moments follow from the original finite third moment.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace BerryEsseen.Mixture

/-- Weighted second moments of the two actual centered sign-noise laws. -/
def signNoiseBudget (P : ProbabilityMeasure ℝ) : ℝ :=
  (P (Set.Ioi 0)ᶜ : ℝ) * (∫ x : ℝ, x ^ 2 ∂negativeSignNoise P) +
    (P (Set.Ioi 0) : ℝ) * (∫ x : ℝ, x ^ 2 ∂positiveSignNoise P)

/-- The first-moment balance fixes the lower conditional center. -/
theorem signCenter_eq_neg_gap_mul_prob {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    signCenter P = -signGap P * (P (Set.Ioi 0) : ℝ) := by
  have hm := integral_marginal_partition P (Set.Ioi 0) measurableSet_Ioi hP.integrable_id
  rw [hP.mean_zero] at hm
  have hw : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  change (P (Set.Ioi 0)ᶜ : ℝ) * signCenter P +
    (P (Set.Ioi 0) : ℝ) * (∫ x : ℝ, x ∂(partitionComponent P (Set.Ioi 0) : Measure ℝ)) = 0 at hm
  have hq : (P (Set.Ioi 0)ᶜ : ℝ) = 1 - (P (Set.Ioi 0) : ℝ) := by linarith
  rw [hq] at hm
  unfold signGap
  nlinarith

/-- Both canonical noises have finite second moments, with no support
assumption beyond the original standardized-law moment hypothesis. -/
theorem signNoises_integrable_sq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    Integrable (fun x : ℝ => x ^ 2) (negativeSignNoise P) ∧
      Integrable (fun x : ℝ => x ^ 2) (positiveSignNoise P) := by
  obtain ⟨hp, hq⟩ := hP.sign_partition_masses_ne_zero
  exact ⟨partitionNoise_integrable_sq P (Set.Ioi 0)ᶜ hq hP.integrable_id hP.integrable_sq _ _,
    partitionNoise_integrable_sq P (Set.Ioi 0) hp hP.integrable_id hP.integrable_sq _ _⟩

theorem signNoiseBudget_nonneg (P : ProbabilityMeasure ℝ) : 0 ≤ signNoiseBudget P := by
  unfold signNoiseBudget
  exact add_nonneg (mul_nonneg (NNReal.coe_nonneg _) (integral_nonneg fun x => sq_nonneg x))
    (mul_nonneg (NNReal.coe_nonneg _) (integral_nonneg fun x => sq_nonneg x))

/-- The total Bernoulli-plus-noise variance is strictly positive. -/
theorem signTotalVariance_pos {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    0 < (P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ) + signNoiseBudget P := by
  obtain ⟨hp, hq⟩ := hP.sign_partition_masses_ne_zero
  have hpr : 0 < (P (Set.Ioi 0) : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hp)
  have hqr : 0 < (P (Set.Ioi 0)ᶜ : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hq)
  exact add_pos_of_pos_of_nonneg (mul_pos hpr hqr) (signNoiseBudget_nonneg P)

/-- Unit variance of the original marginal fixes the affine scale exactly. -/
theorem signGap_sq_mul_variance {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    signGap P ^ 2 *
      ((P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ) + signNoiseBudget P) = 1 := by
  obtain ⟨hp, hq⟩ := hP.sign_partition_masses_ne_zero
  have h0 := partitionNoise_second_moment P (Set.Ioi 0)ᶜ hq
    hP.integrable_id hP.integrable_sq (signCenter P) (signGap P) (ne_of_gt (signGap_pos hP))
  have h1 := partitionNoise_second_moment P (Set.Ioi 0) hp
    hP.integrable_id hP.integrable_sq (signCenter P + signGap P) (signGap P)
    (ne_of_gt (signGap_pos hP))
  have hm := integral_marginal_partition P (Set.Ioi 0) measurableSet_Ioi hP.integrable_sq
  rw [hP.second_moment_one] at hm
  have hw : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  have hc := signCenter_eq_neg_gap_mul_prob hP
  have hmean : (∫ x : ℝ, x ∂(partitionComponent P (Set.Ioi 0) : Measure ℝ)) =
      signCenter P + signGap P := by unfold signGap; ring
  change signGap P ^ 2 * (∫ x : ℝ, x ^ 2 ∂negativeSignNoise P) =
    (∫ x : ℝ, x ^ 2 ∂(partitionComponent P (Set.Ioi 0)ᶜ : Measure ℝ)) -
      2 * signCenter P * signCenter P + signCenter P ^ 2 at h0
  change signGap P ^ 2 * (∫ x : ℝ, x ^ 2 ∂positiveSignNoise P) =
    (∫ x : ℝ, x ^ 2 ∂(partitionComponent P (Set.Ioi 0) : Measure ℝ)) -
      2 * (signCenter P + signGap P) *
        (∫ x : ℝ, x ∂(partitionComponent P (Set.Ioi 0) : Measure ℝ)) +
        (signCenter P + signGap P) ^ 2 at h1
  rw [hmean] at h1
  have e0 : (∫ x : ℝ, x ^ 2 ∂(partitionComponent P (Set.Ioi 0)ᶜ : Measure ℝ)) =
      signCenter P ^ 2 + signGap P ^ 2 * (∫ x : ℝ, x ^ 2 ∂negativeSignNoise P) := by
    nlinarith [h0]
  have e1 : (∫ x : ℝ, x ^ 2 ∂(partitionComponent P (Set.Ioi 0) : Measure ℝ)) =
      (signCenter P + signGap P) ^ 2 +
        signGap P ^ 2 * (∫ x : ℝ, x ^ 2 ∂positiveSignNoise P) := by
    nlinarith [h1]
  rw [e0, e1] at hm
  have hqreal : (P (Set.Ioi 0)ᶜ : ℝ) = 1 - (P (Set.Ioi 0) : ℝ) := by linarith
  unfold signNoiseBudget
  rw [hqreal, hc] at hm
  rw [hqreal]
  nlinarith [hm]

end BerryEsseen.Mixture
