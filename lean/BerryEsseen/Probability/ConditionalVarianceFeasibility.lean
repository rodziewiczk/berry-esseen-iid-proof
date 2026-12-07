module

public import BerryEsseen.Analysis.ConditionalPricing
public import BerryEsseen.Analysis.HankelAndCubicLoss

/-!
# Moment feasibility of the actual conditional variance

The partition is `X > 0` versus `X ≤ 0`, including any atom at zero in the
second component. Write `p = P(X > 0)`, `m = E|X| / 2`, `ρ = E|X|³`, and
`β = E(X|X|)`. The actual conditional means have between-component variance
`1 - θ = m² / (p(1-p))`. The previously proved signwise moment inequality
`m ≥ (1+β²)/(2ρ)` therefore bounds the actual residual variance `θ`.

In particular `ρ² ≤ 3/2` supplies the variance domain `[2/3,1]` required by
the conditional-mean `K` rectangle enclosures. All assertions concern the
same standardized law; no bounded support, central gap, or zero-atom
hypothesis is introduced.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace BerryEsseen

/-- The positive first moment equals the conditional-mean gap times `pq`.
The complementary component is nonpositive, not strictly negative. -/
theorem StandardizedLaw.halfAbsMean_eq_signGap_mul_prob
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    halfAbsMean P = Mixture.signGap P * (P (Set.Ioi 0) : ℝ) *
      (1 - (P (Set.Ioi 0) : ℝ)) := by
  rw [halfAbsMean, setIntegral_eq_prob_mul_partitionComponent]
  have hmean : (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ)) =
      Mixture.signCenter P + Mixture.signGap P := by
    unfold Mixture.signGap
    ring
  rw [hmean, Mixture.signCenter_eq_neg_gap_mul_prob hP]
  ring

/-- Exact between-component variance of the actual sign-conditional means.
Both denominator factors are positive by standardization. -/
theorem StandardizedLaw.one_sub_totalCondVariance_eq_halfAbsMean_sq_div
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    1 - totalCondVariance P = halfAbsMean P ^ 2 /
      ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) := by
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  have hq : 0 < 1 - (P (Set.Ioi 0) : ℝ) := sub_pos.mpr hp.2
  rw [hP.one_sub_totalCondVariance_eq, hP.halfAbsMean_eq_signGap_mul_prob]
  field_simp [hp.1.ne', hq.ne']

/-- Moment-sensitive upper bound for the actual residual variance, retaining
the actual sign probability. -/
theorem StandardizedLaw.totalCondVariance_le_moment_prob
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    totalCondVariance P ≤ 1 - (1 + signedSecondMoment P ^ 2) ^ 2 /
      (4 * thirdAbsoluteMoment P ^ 2 * (P (Set.Ioi 0) : ℝ) *
        (1 - (P (Set.Ioi 0) : ℝ))) := by
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  have hq : 0 < 1 - (P (Set.Ioi 0) : ℝ) := sub_pos.mpr hp.2
  have hpq := mul_pos hp.1 hq
  have hr := hP.thirdAbsoluteMoment_pos
  have hm : (1 + signedSecondMoment P ^ 2) / (2 * thirdAbsoluteMoment P) ≤
      halfAbsMean P := (le_max_left _ _).trans hP.halfAbsMean_ge_max
  have hm0 : 0 ≤ (1 + signedSecondMoment P ^ 2) / (2 * thirdAbsoluteMoment P) :=
    div_nonneg (by positivity) (by positivity)
  have hs := sq_le_sq₀ hm0 hP.halfAbsMean_pos.le |>.2 hm
  have hd := (div_le_div_iff_of_pos_right hpq).2 hs
  have he : ((1 + signedSecondMoment P ^ 2) / (2 * thirdAbsoluteMoment P)) ^ 2 /
        ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) =
      (1 + signedSecondMoment P ^ 2) ^ 2 /
        (4 * thirdAbsoluteMoment P ^ 2 * (P (Set.Ioi 0) : ℝ) *
          (1 - (P (Set.Ioi 0) : ℝ))) := by
    field_simp
    ring
  rw [he, ← hP.one_sub_totalCondVariance_eq_halfAbsMean_sq_div] at hd
  linarith

/-- Eliminating the sign probability by `p(1-p) ≤ 1/4` preserves the signed
second-moment improvement. -/
theorem StandardizedLaw.totalCondVariance_le_moment
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    totalCondVariance P ≤ 1 - (1 + signedSecondMoment P ^ 2) ^ 2 /
      thirdAbsoluteMoment P ^ 2 := by
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  have hq : 0 < 1 - (P (Set.Ioi 0) : ℝ) := sub_pos.mpr hp.2
  have hr := hP.thirdAbsoluteMoment_pos
  have hr2 : 0 < thirdAbsoluteMoment P ^ 2 := sq_pos_of_pos hr
  have hd : 0 < 4 * thirdAbsoluteMoment P ^ 2 * (P (Set.Ioi 0) : ℝ) *
      (1 - (P (Set.Ioi 0) : ℝ)) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hr2) hp.1) hq
  have hpq : 4 * (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) ≤ 1 := by
    nlinarith [sq_nonneg ((P (Set.Ioi 0) : ℝ) - 1 / 2)]
  have hden : 4 * thirdAbsoluteMoment P ^ 2 * (P (Set.Ioi 0) : ℝ) *
      (1 - (P (Set.Ioi 0) : ℝ)) ≤ thirdAbsoluteMoment P ^ 2 := by
    convert mul_le_mul_of_nonneg_left hpq hr2.le using 1 <;> ring
  have hfrac := div_le_div_of_nonneg_left
    (sq_nonneg (1 + signedSecondMoment P ^ 2)) hd hden
  exact hP.totalCondVariance_le_moment_prob.trans (sub_le_sub_left hfrac 1)

/-- The moment condition `ρ² ≤ 3/2` acquires the upper variance gate `θ ≤ 1/3`.
It is not an assertion that this moment condition holds for every law. -/
theorem StandardizedLaw.totalCondVariance_le_one_third
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hr : thirdAbsoluteMoment P ^ 2 ≤ 3 / 2) :
    totalCondVariance P ≤ 1 / 3 := by
  have hrpos : 0 < thirdAbsoluteMoment P ^ 2 := sq_pos_of_pos hP.thirdAbsoluteMoment_pos
  have hnum : 1 ≤ (1 + signedSecondMoment P ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (signedSecondMoment P), sq_nonneg (signedSecondMoment P ^ 2)]
  have hfrac : (2 / 3 : ℝ) ≤ (1 + signedSecondMoment P ^ 2) ^ 2 /
      thirdAbsoluteMoment P ^ 2 := by
    rw [le_div_iff₀ hrpos]
    nlinarith
  linarith [hP.totalCondVariance_le_moment]

/-- The actual between-component variance lies in the complete domain of the
proved conditional-mean `K` monotonicity theorem. -/
theorem StandardizedLaw.one_sub_totalCondVariance_mem_Icc
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hr : thirdAbsoluteMoment P ^ 2 ≤ 3 / 2) :
    1 - totalCondVariance P ∈ Set.Icc (2 / 3 : ℝ) 1 := by
  exact ⟨by linarith [hP.totalCondVariance_le_one_third hr],
    by linarith [totalCondVariance_nonneg P]⟩

/-- At the minimal third absolute moment, the actual sign residual has zero
variance. This is an equality for the original conditional means. -/
theorem StandardizedLaw.totalCondVariance_eq_zero_of_thirdAbsoluteMoment_eq_one
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hr : thirdAbsoluteMoment P = 1) : totalCondVariance P = 0 := by
  have h := hP.totalCondVariance_le_moment
  rw [hr] at h
  norm_num at h
  have hnum : 1 ≤ (1 + signedSecondMoment P ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (signedSecondMoment P), sq_nonneg (signedSecondMoment P ^ 2)]
  exact le_antisymm (by linarith) (totalCondVariance_nonneg P)

/-- Lower-half probability cells: the moment cap supplies both variance
endpoints needed by the conditional-mean `K` rectangle theorem. -/
theorem StandardizedLaw.conditionalMeanK_mem_Icc_of_moment_le_half
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hr : thirdAbsoluteMoment P ^ 2 ≤ 3 / 2) {l u : ℝ}
    (hl : 0 < l) (hu : u ≤ 1 / 2)
    (hp : (P (Set.Ioi 0) : ℝ) ∈ Set.Icc l u) :
    conditionalMeanK (P (Set.Ioi 0) : ℝ) (1 - totalCondVariance P) ∈
      Set.Icc (conditionalMeanK u (2 / 3)) (conditionalMeanK l 1) := by
  exact conditionalMeanK_mem_Icc_of_le_half hl hu hp le_rfl le_rfl
    (hP.one_sub_totalCondVariance_mem_Icc hr)

/-- Upper-half probability cells retain their own variance-endpoint order;
no reflection of the original law or its zero atom is used. -/
theorem StandardizedLaw.conditionalMeanK_mem_Icc_of_moment_ge_half
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hr : thirdAbsoluteMoment P ^ 2 ≤ 3 / 2) {l u : ℝ}
    (hl : 1 / 2 ≤ l) (hu : u < 1)
    (hp : (P (Set.Ioi 0) : ℝ) ∈ Set.Icc l u) :
    conditionalMeanK (P (Set.Ioi 0) : ℝ) (1 - totalCondVariance P) ∈
      Set.Icc (conditionalMeanK u 1) (conditionalMeanK l (2 / 3)) := by
  exact conditionalMeanK_mem_Icc_of_ge_half hl hu hp le_rfl le_rfl
    (hP.one_sub_totalCondVariance_mem_Icc hr)

/-- Actual `K₁` of the sign-conditional-mean random variable in a lower-half
probability cell. The moment cap acquires the variance gate, while the stated
probability cell must still be supplied for the same law. -/
theorem StandardizedLaw.k1FromMoments_signMean_mem_Icc_of_moment_le_half
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hr : thirdAbsoluteMoment P ^ 2 ≤ 3 / 2) {l u : ℝ}
    (hl : 0 < l) (hu : u ≤ 1 / 2)
    (hp : (P (Set.Ioi 0) : ℝ) ∈ Set.Icc l u) :
    k1FromMoments
      (∫ x : ℝ, signMean P x * |signMean P x| ^ 3 ∂(P : Measure ℝ))
      (∫ x : ℝ, signMean P x * |signMean P x| ∂(P : Measure ℝ))
      (∫ x : ℝ, |signMean P x| ^ 3 ∂(P : Measure ℝ))
      (∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)) ∈
      Set.Icc (-conditionalMeanK l 1) (-conditionalMeanK u (2 / 3)) := by
  rw [hP.k1FromMoments_signMean]
  exact neg_conditionalMeanK_mem_Icc_of_le_half hl hu hp le_rfl le_rfl
    (hP.one_sub_totalCondVariance_mem_Icc hr)

/-- Actual `K₁` of the sign-conditional-mean random variable in an upper-half
probability cell, with the reflected corner order proved directly. -/
theorem StandardizedLaw.k1FromMoments_signMean_mem_Icc_of_moment_ge_half
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hr : thirdAbsoluteMoment P ^ 2 ≤ 3 / 2) {l u : ℝ}
    (hl : 1 / 2 ≤ l) (hu : u < 1)
    (hp : (P (Set.Ioi 0) : ℝ) ∈ Set.Icc l u) :
    k1FromMoments
      (∫ x : ℝ, signMean P x * |signMean P x| ^ 3 ∂(P : Measure ℝ))
      (∫ x : ℝ, signMean P x * |signMean P x| ∂(P : Measure ℝ))
      (∫ x : ℝ, |signMean P x| ^ 3 ∂(P : Measure ℝ))
      (∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)) ∈
      Set.Icc (-conditionalMeanK l (2 / 3)) (-conditionalMeanK u 1) := by
  rw [hP.k1FromMoments_signMean]
  exact neg_conditionalMeanK_mem_Icc_of_ge_half hl hu hp le_rfl le_rfl
    (hP.one_sub_totalCondVariance_mem_Icc hr)

end BerryEsseen
