module

public import UniformTail.MiddleStrips
public import UniformTail.AdjacentStrips
public import UniformTail.QuietContact

/-! Reduction to an exact binomial jump at the first violating index.
All the noise comparisons work at the same attained score. Once their
middle strips are covered, any putative counterexample has zero noise.
It is enough to test the signed score at its stationary interior jump. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.ClusterSide Sharp.FixedIndex
namespace Sharp.UniformTail

theorem first_noise_nonpositive (roots : RootCatalog)
    (same : roots.rows = Windows.allWindows.map (fun w => w.val.cell))
    (middle : NoisyStripCover 191 407) {n : ℕ} (hn : 19 ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n) :
    lowerAmountAt n P + upperAmountAt n P ≤ 0 := by
  apply le_of_not_gt
  intro noise
  obtain ⟨i,a,hs,actual,paid,mass⟩ := first_violation_placement roots hn f previous bad
  have membership := (List.mem_filter.mp hs).1
  rw [same] at membership
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp membership
  have admitted := w.val.admits_of_contains w.property f.law actual mass
  have member : w.val.cell ∈ stripRows Windows.allWindows i :=
    List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨hw,admitted⟩,rfl⟩
  obtain ⟨lo,hi⟩ := Windows.strip_range member
  by_cases left : i.val ≤ 190
  · exact Wings.excluded (Or.inl ⟨lo,left⟩) member hn f previous bad actual paid mass
  by_cases right : 408 ≤ i.val
  · exact Wings.excluded (Or.inr ⟨right,hi⟩) member hn f previous bad actual paid mass
  exact middle i (by omega) (by omega) _ member hn f previous bad actual paid mass noise

theorem stationary_counterexample (roots : RootCatalog)
    (same : roots.rows = Windows.allWindows.map (fun w => w.val.cell))
    (middle : NoisyStripCover 191 407) {n : ℕ} (hn : 19 ≤ n)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n) :
    ∃ (p : ℝ) (k : ℕ), p ∈ Ioo (0:ℝ) 1 ∧ 0 < k ∧ k < n ∧
      binaryRightScore p n k = optimalConstant n ∧
      binaryParameterSlope n k (k+1) 1 (optimalConstant n) p = 0 := by
  obtain ⟨P,H,f⟩ := exists_first_violation (by omega) previous bad
  have quiet := first_noise_nonpositive roots same middle hn f previous bad
  obtain ⟨k,positive,inside,_,score,stationary⟩ := quiet_contact (by omega) f bad quiet
  exact ⟨_, k, f.law.real_positive_weight_mem_Ioo, positive, inside, score, stationary⟩

end Sharp.UniformTail
#print axioms Sharp.UniformTail.stationary_counterexample
