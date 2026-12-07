module

public import UniformTail.Windows.Band16
public import UniformTail.RootBands.Plan16

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band16_rows : RootBands.plan16.rows = band16.map (fun r => r.val.cell) := rfl

end Sharp.UniformTail.Windows
