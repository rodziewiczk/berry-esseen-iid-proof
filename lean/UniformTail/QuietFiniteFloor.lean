module

public import UniformTail.QuietFloorTransfer
public import UniformTail.QuietRange329
public import UniformTail.QuietRange396
public import BerryEsseen.Analysis.FiniteFloorMidReserve
public import BerryEsseen.Analysis.FiniteFloorLowerReserve

/-! On these finite indices the one-sided floor mesh applies without the
sharper stationary-phase interval. Its last block has a slightly narrower
probability window, already forced by the moment rows from 396 onward. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen BerryEsseen.BinaryGrid Sharp.FixedIndex
namespace Sharp.UniformTail

theorem quiet_excluded_329_to_420 (roots : RootCatalog)
    (same : roots.rows = Windows.allWindows.map (fun w => w.val.cell))
    {n : ℕ} (hn : 329 ≤ n) (top : n ≤ 420) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (quiet : lowerAmountAt n P + upperAmountAt n P ≤ 0) : False := by
  obtain ⟨prob,threshold⟩ := QuietWindow.rectangle329 roots same hn f previous bad quiet
  apply quiet_floor_excluded_by_score hn f bad quiet prob threshold
  intro k displacement
  have broad : (P (Ioi 0):ℝ) ∈ Icc (380/1000:ℝ) (445/1000) :=
    ⟨by linarith only [prob.1],by linarith only [prob.2]⟩
  apply le_trans _ (sub_le_self esseenConstant (by positivity : 0 ≤ (1/500:ℝ)/n))
  by_cases small : n ≤ 360
  · exact (finite_floor_reserve_329_through_360 hn small broad displacement).le
  by_cases middle : n ≤ 399
  · exact (finite_floor_reserve_361_through_399 (by omega) middle broad displacement).le
  have narrow := (QuietWindow.rectangle396 roots same (by omega) f previous bad quiet).1
  exact (finite_floor_reserve_400_through_420 (by omega) top narrow displacement).le

end Sharp.UniformTail
#print axioms Sharp.UniformTail.quiet_excluded_329_to_420
