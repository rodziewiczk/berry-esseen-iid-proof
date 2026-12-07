module

public import UniformTail.QuietRowRectangle

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.FixedIndex
namespace Sharp.UniformTail.QuietWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rows2917 : allRows 2917 ⟨408/1000,430/1000⟩ := by decide +kernel

theorem rectangle2917 (roots : RootCatalog)
    (same : roots.rows = Windows.allWindows.map (fun w => w.val.cell))
    {n : ℕ} (hn : 2917 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (quiet : lowerAmountAt n P+upperAmountAt n P ≤ 0) :
    (P (Ioi 0):ℝ) ∈ Icc (408/1000:ℝ) (430/1000) ∧ |H| ≤ 63/50 := by
  obtain ⟨mass,h⟩ := rectangle_of_checks (by decide : 19 ≤ 2917) (by decide +kernel) (by decide +kernel)
    rows2917 roots same hn f previous bad quiet
  exact ⟨by simpa [RationalRange.Contains] using mass,h⟩

end Sharp.UniformTail.QuietWindow
#print axioms Sharp.UniformTail.QuietWindow.rectangle2917
