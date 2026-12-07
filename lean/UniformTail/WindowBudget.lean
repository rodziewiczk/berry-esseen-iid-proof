module

public import UniformTail.Windows.Catalog

/-! A uniform scaled defect budget holds on every surviving row. The same
table gives a short raw threshold once the third absolute moment is at
most 1.1. Both statements concern the original projected rows. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.FixedIndex
namespace Sharp.UniformTail.Windows

private def rowBudget (a : ProjectedCell) : Bool :=
  let b := a.row.bounds
  decide (19*b.defect ≤ 30 ∧ (16/15 < a.moments.rho.lo ∨ 19*b.defect ≤ 8) ∧ (11/10 < a.moments.rho.lo ∨ (b.minus ≤ 63/50 ∧ b.plus ≤ 63/50)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked : allWindows.all (fun w => rowBudget w.val.cell) := by decide +kernel

theorem row_budget {a : ProjectedCell} (member : a ∈ allWindows.map (fun w => w.val.cell)) :
    19*a.row.bounds.defect ≤ 30 ∧
      (16/15 < a.moments.rho.lo ∨ 19*a.row.bounds.defect ≤ 8) ∧
      (11/10 < a.moments.rho.lo ∨ (a.row.bounds.minus ≤ 63/50 ∧ a.row.bounds.plus ≤ 63/50)) := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp member
  exact of_decide_eq_true (List.all_eq_true.mp checked w hw)

theorem low_moment_budget {a : ProjectedCell} (member : a ∈ allWindows.map (fun w => w.val.cell))
    {P : ProbabilityMeasure ℝ} {H : ℝ} (actual : a.Contains P H) (low : thirdAbsoluteMoment P ≤ 16/15) :
    19*(a.row.bounds.defect:ℝ) ≤ 8 := by
  rcases (row_budget member).2.1 with high | cap
  · have hi : (16/15:ℝ) < (a.moments.rho.lo:ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_lt (K:=ℝ)).mpr high)
    linarith only [hi,actual.1.firstMoments.moments.1.1,low]
  · exact_mod_cast cap

theorem low_moment_threshold {a : ProjectedCell} (member : a ∈ allWindows.map (fun w => w.val.cell))
    {P : ProbabilityMeasure ℝ} {H : ℝ} (actual : a.Contains P H) (low : thirdAbsoluteMoment P ≤ 11/10) :
    |H| ≤ 63/50 := by
  rcases (row_budget member).2.2 with high | cut
  · have hi : (11/10:ℝ) < (a.moments.rho.lo:ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_lt (K:=ℝ)).mpr high)
    linarith only [hi,actual.1.firstMoments.moments.1.1,low]
  · have left : (a.row.bounds.minus:ℝ) ≤ 63/50 := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr cut.1)
    have right : (a.row.bounds.plus:ℝ) ≤ 63/50 := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr cut.2)
    exact abs_le.mpr ⟨by linarith only [actual.2.budget.2.1,left],actual.2.budget.2.2.trans right⟩

end Sharp.UniformTail.Windows
#print axioms Sharp.UniformTail.Windows.row_budget
