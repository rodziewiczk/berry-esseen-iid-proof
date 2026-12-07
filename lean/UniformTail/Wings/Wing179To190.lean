module

public import UniformTail.Wings.Wing179To190Data
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Wing179To190
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem excluded : HullExcluded problem :=
  excluded_by_moments (t:=problem) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) binary_valid checked guarded last_radii last_geometry impossible

private theorem checked_rows : (rowsTouching Windows.allWindows 179 190).all
    (fun a => routesRow (massBlock 179 190) a [problem]) := by decide +kernel
theorem all_rows {i : Fin 840} (low : 179 ≤ i.val) (high : i.val ≤ 190)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : RowExcluded i a :=
  block_excludes checked_rows (@excluded) low high member

end Sharp.UniformTail.Wing179To190
#print axioms Sharp.UniformTail.Wing179To190.all_rows
