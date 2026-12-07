module

public import UniformTail.Windows.Band19
public import UniformTail.RootBands.Plan19

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band19_rows : RootBands.plan19.rows = band19.map (fun r => r.val.cell) := rfl

end Sharp.UniformTail.Windows
