module

public import UniformTail.Windows.Band15
public import UniformTail.RootBands.Plan15

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band15_rows : RootBands.plan15.rows = band15.map (fun r => r.val.cell) := rfl

end Sharp.UniformTail.Windows
