module

public import UniformTail.Windows.Band23
public import UniformTail.RootBands.Plan23

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band23_rows : RootBands.plan23.rows = band23.map (fun r => r.val.cell) := rfl

end Sharp.UniformTail.Windows
