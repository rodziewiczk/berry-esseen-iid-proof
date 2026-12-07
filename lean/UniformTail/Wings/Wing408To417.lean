module

public import UniformTail.Wings.Wing408To417Data
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Wing408To417
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem checked_rows : (rowsTouching Windows.allWindows 408 417).all
    (fun a => routesRow (massBlock 408 417) a [problem]) := by decide +kernel
theorem all_rows {i : Fin 840} (low : 408 ≤ i.val) (high : i.val ≤ 417)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : RowExcluded i a :=
  block_excludes checked_rows (@excluded) low high member

end Sharp.UniformTail.Wing408To417
#print axioms Sharp.UniformTail.Wing408To417.all_rows
