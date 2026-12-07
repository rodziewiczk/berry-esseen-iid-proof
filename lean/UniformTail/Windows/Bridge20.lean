module

public import UniformTail.Windows.Band20
public import UniformTail.RootBands.Plan20

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem band20_rows : RootBands.plan20.rows = band20.map (fun r => r.val.cell) := rfl

end Sharp.UniformTail.Windows
