module

public import UniformTail.Windows.Band17
public import UniformTail.RootBands.Plan17

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band17_rows : RootBands.plan17.rows = band17.map (fun r => r.val.cell) := rfl

end Sharp.UniformTail.Windows
