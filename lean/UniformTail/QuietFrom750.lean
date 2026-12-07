module

public import UniformTail.QuietScoreTransfer
public import UniformTail.QuietRange750
public import UniformTail.QuietFrom2917
public import BerryEsseen.Analysis.StationaryLowReserve

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.FixedIndex
namespace Sharp.UniformTail

theorem quiet_excluded_from_750 (roots : RootCatalog)
    (same : roots.rows = Windows.allWindows.map (fun w => w.val.cell))
    {n : ℕ} (hn : 750 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (quiet : lowerAmountAt n P + upperAmountAt n P ≤ 0) : False := by
  by_cases high : 2917 ≤ n
  · exact quiet_excluded_from_2917 roots same high f previous bad quiet
  obtain ⟨prob,threshold⟩ := QuietWindow.rectangle750 roots same hn f previous bad quiet
  apply quiet_excluded_by_score (by omega) f previous bad quiet
    ⟨by linarith only [prob.1],by linarith only [prob.2]⟩ threshold
  intro k displacement
  have bounded := stationary_binomial_atom_reserve_421_through_2916 (n:=n) (k:=k) prob (by omega) (by omega) displacement
  have reserve : 0 ≤ (1/500:ℝ)/n := by positivity
  linarith only [bounded,reserve]

end Sharp.UniformTail
#print axioms Sharp.UniformTail.quiet_excluded_from_750
