module
public import UniformTail.QuietRowRectangle

@[expose] public section
namespace Sharp.UniformTail.QuietWindow
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem from51 : allRows 51 ⟨2700/10000,5050/10000⟩ := by decide +kernel
theorem from100 : allRows 100 ⟨3300/10000,5000/10000⟩ := by decide +kernel
theorem from170 : allRows 170 ⟨3600/10000,4700/10000⟩ := by decide +kernel
theorem thresholds : Windows.allWindows.all
    (fun w => decide (w.val.cell.row.bounds.minus ≤ 2 ∧ w.val.cell.row.bounds.plus ≤ 2)) := by decide +kernel

end Sharp.UniformTail.QuietWindow
