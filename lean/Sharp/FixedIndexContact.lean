module

public import BerryEsseen.Probability.PredecessorContact

/-! At the first violating index the marginal and the threshold can be
chosen together. The same pair is used in the contact and CDF inequalities. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp.FixedIndex

structure FirstViolation (n : ℕ) (P : ProbabilityMeasure ℝ) (H : ℝ) : Prop where
  law : StandardizedLaw P
  compact : IsCompact (P : Measure ℝ).support
  attains : Real.sqrt n / thirdAbsoluteMoment P *
    (rawSumCDF P n H - gaussianCDF (H / Real.sqrt n)) = optimalConstant n
  violates : esseenConstant * thirdAbsoluteMoment P / Real.sqrt n <
    closedCDF (normalizedSumLaw P n) (H / Real.sqrt n) - gaussianCDF (H / Real.sqrt n)
  contact : ∀ t ∈ (P : Measure ℝ).support,
    0 < predecessorGaussianTerm n H t + optimalConstant n *
      (-|t|^3 + 3/2 * thirdAbsoluteMoment P * t^2 + 3 * signedSecondMoment P * t +
        thirdAbsoluteMoment P * supportScaleExcess n)

theorem FirstViolation.score_le_normalized {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (first : FirstViolation n P H) : optimalConstant n ≤ normalizedScore P n := by
  have upper := positiveCdfScore_le_normalizedScore P first.law n (H/Real.sqrt n)
  unfold Mixture.positiveCdfScore at upper
  rw [closedCDF_normalizedSumLaw_raw P n hn H] at upper
  change Real.sqrt n / thirdAbsoluteMoment P * (rawSumCDF P n H - _) ≤ _ at upper
  rwa [first.attains] at upper

theorem exists_first_violation {n : ℕ} (hn : 1 < n)
    (pred : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n) :
    ∃ (P : ProbabilityMeasure ℝ) (H : ℝ), FirstViolation n P H := by
  have hn₀ : 0 < n := by omega
  have hnℝ : (1 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨P, law, compact, H, attains, _⟩ := exists_compact_attaining_contact n hn₀
  have hr := law.thirdAbsoluteMoment_pos
  refine ⟨P, H, law, compact, attains, ?_, ?_⟩
  · have high := lt_of_lt_of_eq bad attains.symm
    rw [div_mul_eq_mul_div, lt_div_iff₀ hr, mul_comm (Real.sqrt n) _] at high
    rw [closedCDF_normalizedSumLaw_raw P n hn₀ H]
    exact (div_lt_iff₀ (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < n))).mpr high
  · intro t ht
    have cmp := predecessor_contact_of_attains law n hn H esseenConstant pred attains t ht
    have negative := mul_neg_of_pos_of_neg
      (mul_pos (mul_pos hr (supportScale_pos hnℝ)) (by linarith : (0 : ℝ) < n)) (sub_neg.mpr bad)
    linarith only [cmp, negative]

end Sharp.FixedIndex
