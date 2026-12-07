module
public import UniformTail.QuietFiniteSigned
public import UniformTail.QuietFiniteFloor
public import UniformTail.QuietFiniteEdges
import all UniformTail.QuietFiniteEdges
public import UniformTail.QuietRange625
public import UniformTail.MiddleEdgeRows.Complete
public import UniformTail.QuietFrom750

/-! The finite signed meshes and the unbounded central estimate overlap
at adjacent integer ranges. They all concern the same possible Bernoulli
contact and the same induction premise. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen BerryEsseen.BinaryGrid Sharp.FixedIndex
namespace Sharp.UniformTail

theorem quiet_excluded_from_275 (roots : RootCatalog)
    (same : roots.rows = Windows.allWindows.map (fun w => w.val.cell))
    {n : ℕ} (hn : 275 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (quiet : lowerAmountAt n P+upperAmountAt n P ≤ 0) : False := by
  by_cases a : n ≤ 328
  · exact quiet_excluded_275_to_328 roots same hn a f previous bad quiet
  by_cases b : n ≤ 420
  · exact quiet_excluded_329_to_420 roots same (by omega) b f previous bad quiet
  by_cases c : n ≤ 624
  · exact quiet_excluded_421_to_624 roots same (by omega) c f previous bad quiet
  by_cases d : n ≤ 699
  · obtain ⟨prob,threshold⟩ := QuietWindow.rectangle625 roots same (by omega) f previous bad quiet
    apply quiet_excluded_by_score (by omega) f previous bad quiet
      ⟨by linarith only [prob.1],by linarith only [prob.2]⟩ threshold
    intro k displacement
    exact score_on_band (by omega) (by omega) prob displacement
      (middleEdges_sound (by omega) d (middleEdges_checked (by omega) d))
  by_cases e : n ≤ 749
  · exact quiet_excluded_700_to_749 roots same (by omega) e f previous bad quiet
  exact quiet_excluded_from_750 roots same (by omega) f previous bad quiet

end Sharp.UniformTail
#print axioms Sharp.UniformTail.quiet_excluded_from_275
