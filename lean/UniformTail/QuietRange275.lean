module

public import UniformTail.QuietRowRectangle

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.FixedIndex
namespace Sharp.UniformTail.QuietWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rows275 : allRows 275 ⟨380/1000,470/1000⟩ := by decide +kernel

theorem rectangle275 (roots : RootCatalog)
    (same : roots.rows = Windows.allWindows.map (fun w => w.val.cell))
    {n : ℕ} (hn : 275 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (quiet : lowerAmountAt n P+upperAmountAt n P ≤ 0) :
    (P (Ioi 0):ℝ) ∈ Icc (380/1000:ℝ) (470/1000) ∧ |H| ≤ 63/50 := by
  obtain ⟨mass,h⟩ := rectangle_of_checks (by decide : 19 ≤ 275) (by decide +kernel) (by decide +kernel)
    rows275 roots same hn f previous bad quiet
  exact ⟨by simpa [RationalRange.Contains] using mass,h⟩

end Sharp.UniformTail.QuietWindow
#print axioms Sharp.UniformTail.QuietWindow.rectangle275
