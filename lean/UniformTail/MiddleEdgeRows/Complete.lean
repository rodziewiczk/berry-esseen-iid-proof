module
public import UniformTail.MiddleEdgeRows.From630
public import UniformTail.MiddleEdgeRows.From635
public import UniformTail.MiddleEdgeRows.From640
public import UniformTail.MiddleEdgeRows.From645
public import UniformTail.MiddleEdgeRows.From650
public import UniformTail.MiddleEdgeRows.From655
public import UniformTail.MiddleEdgeRows.From660
public import UniformTail.MiddleEdgeRows.From665
public import UniformTail.MiddleEdgeRows.From670
public import UniformTail.MiddleEdgeRows.From675
public import UniformTail.MiddleEdgeRows.From680
public import UniformTail.MiddleEdgeRows.From685
public import UniformTail.MiddleEdgeRows.From690
public import UniformTail.MiddleEdgeRows.From695

public section
namespace Sharp.UniformTail
open BerryEsseen.BinaryGrid

private theorem checkedPage (b : Fin 15) :
    fiveEdgeIndices (625+5*b.val) := by
  fin_cases b
  · exact edges625
  · exact edges630
  · exact edges635
  · exact edges640
  · exact edges645
  · exact edges650
  · exact edges655
  · exact edges660
  · exact edges665
  · exact edges670
  · exact edges675
  · exact edges680
  · exact edges685
  · exact edges690
  · exact edges695

theorem middleEdges_checked {n : ℕ} (lo : 625 ≤ n) (hi : n ≤ 699) : middleEdges n := by
  let b : Fin 15 := ⟨(n-625)/5,by omega⟩
  let j := (n-625)%5
  have member : j ∈ List.range 5 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have exactIndex : 625+5*b.val+j=n := by dsimp [b,j]; omega
  have passed := List.all_eq_true.mp (checkedPage b) j member
  change middleEdges (625+5*b.val+j) = true at passed
  rwa [exactIndex] at passed

end Sharp.UniformTail
