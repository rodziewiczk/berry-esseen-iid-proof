module

public import UniformTail.Wings.Wing166To178
public import UniformTail.Wings.Wing179To190
public import UniformTail.Wings.Wing408To417

@[expose] public section
namespace Sharp.UniformTail.Wings
open Sharp.FixedIndex

theorem excluded {i : Fin 840} (outside : (166 ≤ i.val ∧ i.val ≤ 190) ∨ (408 ≤ i.val ∧ i.val ≤ 417))
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : RowExcluded i a := by
  by_cases inside : 166 ≤ i.val ∧ i.val ≤ 178
  · exact Wing166To178.all_rows inside.1 inside.2 member
  by_cases inside : 179 ≤ i.val ∧ i.val ≤ 190
  · exact Wing179To190.all_rows inside.1 inside.2 member
  by_cases inside : 408 ≤ i.val ∧ i.val ≤ 417
  · exact Wing408To417.all_rows inside.1 inside.2 member
  omega

end Sharp.UniformTail.Wings
#print axioms Sharp.UniformTail.Wings.excluded
