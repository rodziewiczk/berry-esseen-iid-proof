module

public import UniformTail.Windows.Catalog

/-! Initial projection leaves only a contiguous band of sign probabilities.
The two tests per row in WindowRow.check include the shared endpoints. -/

@[expose] public section
open Sharp.FixedIndex
namespace Sharp.UniformTail.Windows

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem window_limits : allWindows.all
    (fun w => decide (166 ≤ w.val.first ∧ w.val.last ≤ 417)) := by decide +kernel

theorem strip_range {i : Fin 840} {a : ProjectedCell} (member : a ∈ stripRows allWindows i) :
    166 ≤ i.val ∧ i.val ≤ 417 := by
  obtain ⟨w,hw,_⟩ := List.mem_map.mp member
  obtain ⟨found,active⟩ := List.mem_filter.mp hw
  change decide (w.val.first ≤ i.val ∧ i.val ≤ w.val.last) = true at active
  have limits : 166 ≤ w.val.first ∧ w.val.last ≤ 417 := of_decide_eq_true (List.all_eq_true.mp window_limits w found)
  have interval := of_decide_eq_true active
  exact ⟨limits.1.trans interval.1, interval.2.trans limits.2⟩

end Sharp.UniformTail.Windows
#print axioms Sharp.UniformTail.Windows.strip_range
