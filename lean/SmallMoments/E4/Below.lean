module

public import Sharp.FixedIndexContact
public import BerryEsseen.Probability.FiniteSupportFourier

/-! Below Appendix E.4 the manuscript continues the jump comparison.
Here we reuse the bounded-support Fourier estimate also needed at 13 and 14.
It reduces only the interval [23/20, 71/50) to a contradiction. The
remaining count certificates see the same attaining pair below 23/20. -/

public section
open BerryEsseen MeasureTheory
namespace Sharp.SmallMoments.Compact

theorem below_count_cutoff {n : ℕ} (lo : 10 ≤ n) (hi : n ≤ 12)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (first : FixedIndex.FirstViolation n P H)
    (pred : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (below : thirdAbsoluteMoment P < 71/50) :
    thirdAbsoluteMoment P < 23/20 := by
  by_contra! large
  have support : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3:ℝ) := by
    filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with x hx
    exact (support_abs_lt_ten_to_fourteen_le_71_50 first.law lo (by omega)
      pred bad first.attains below.le hx).le
  have upper := first.law.normalizedScore_ten_to_fourteen_lt_fourier_cap_of_abs_le_three
    ⟨lo, by omega⟩ support ⟨large, below.le⟩
  exact bad.not_ge ((first.score_le_normalized (by omega)).trans (upper.le.trans certConstCE_lower.le))

end Sharp.SmallMoments.Compact
