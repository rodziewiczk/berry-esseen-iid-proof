module

public import UniformTail.Windows.Band21
public import UniformTail.RootBands.Plan21

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band21_rows : RootBands.plan21.rows = band21.map (fun r => r.val.cell) := rfl

end Sharp.UniformTail.Windows
