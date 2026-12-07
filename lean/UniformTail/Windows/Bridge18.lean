module

public import UniformTail.Windows.Band18
public import UniformTail.RootBands.Plan18

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band18_rows : RootBands.plan18.rows = band18.map (fun r => r.val.cell) := rfl

end Sharp.UniformTail.Windows
