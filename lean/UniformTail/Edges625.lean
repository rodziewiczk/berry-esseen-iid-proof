module
public import UniformTail.MiddleBinaryEdges

@[expose] public section
namespace Sharp.UniformTail
open BerryEsseen.BinaryGrid

def fiveEdgeIndices (first : ℕ) : Bool :=
  (List.range 5).all fun j => middleEdges (first+j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem edges625 : fiveEdgeIndices 625 := by decide +kernel

end Sharp.UniformTail
#print axioms Sharp.UniformTail.edges625
