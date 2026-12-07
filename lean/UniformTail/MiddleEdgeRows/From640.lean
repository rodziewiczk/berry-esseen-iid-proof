module
public import UniformTail.Edges625

public section
namespace Sharp.UniformTail

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem edges640 : fiveEdgeIndices 640 := by decide +kernel

end Sharp.UniformTail
