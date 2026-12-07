module

public import UniformTail.QuietRowRectangle

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.FixedIndex
namespace Sharp.UniformTail.QuietWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rows700 : allRows 700 ⟨394/1000,438/1000⟩ := by decide +kernel

theorem rectangle700 (roots : RootCatalog)
    (same : roots.rows = Windows.allWindows.map (fun w => w.val.cell))
    {n : ℕ} (hn : 700 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (quiet : lowerAmountAt n P+upperAmountAt n P ≤ 0) :
    (P (Ioi 0):ℝ) ∈ Icc (394/1000:ℝ) (438/1000) ∧ |H| ≤ 63/50 := by
  obtain ⟨mass,h⟩ := rectangle_of_checks (by decide : 19 ≤ 700) (by decide +kernel) (by decide +kernel)
    rows700 roots same hn f previous bad quiet
  exact ⟨by simpa [RationalRange.Contains] using mass,h⟩

end Sharp.UniformTail.QuietWindow
#print axioms Sharp.UniformTail.QuietWindow.rectangle700
