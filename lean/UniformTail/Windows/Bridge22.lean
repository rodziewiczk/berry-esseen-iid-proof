module

public import UniformTail.Windows.Band22
public import UniformTail.RootBands.Plan22

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band22_rows : RootBands.plan22.rows = band22.map (fun r => r.val.cell) := rfl

end Sharp.UniformTail.Windows
