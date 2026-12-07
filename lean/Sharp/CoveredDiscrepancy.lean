module

public import Sharp.CountCover

/-! Combine the binomial rectangle bounds at the raw threshold of the
same marginal law. The placement and normalization use the same sample size. -/

@[expose] public section
open BerryEsseen MeasureTheory Set Sharp.IidCounts
namespace Sharp

theorem CountCover.bound_at_threshold {n : ℕ} {c : CountCover} (covered : c.check n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P)
    (mass : c.domain.probability.Contains (p P)) (threshold : c.domain.threshold.Contains H)
    (noise : (n : ℝ) * (totalVariance P - p P * (1 - p P)) ≤ c.domain.noise)
    (rectangles : ∀ s ∈ c.slabs, ∀ r ∈ s.rectangles, ∀ u : ℝ,
      r.probability.Contains (p P) → r.phase.Contains u →
      (r.count : ℝ) + u = n * p P + H / gap P →
      -u / c.domain.separation ∈ Icc (r.witness.val.left : ℝ) r.witness.val.right →
      closedCDF (normalizedSumLaw P n) (H / Real.sqrt n) - gaussianCDF (H / Real.sqrt n)
        ≤ esseenConstant * thirdAbsoluteMoment P / Real.sqrt n) :
    closedCDF (normalizedSumLaw P n) (H / Real.sqrt n) - gaussianCDF (H / Real.sqrt n)
      ≤ esseenConstant * thirdAbsoluteMoment P / Real.sqrt n := by
  obtain ⟨s, hs, r, hr, u, _, _, hp, hu, position, phase⟩ :=
    c.sound covered law mass threshold noise
  exact rectangles s hs r hr u hp hu position phase

end Sharp
