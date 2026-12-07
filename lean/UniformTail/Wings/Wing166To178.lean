module

public import UniformTail.Wings.Wing166To178Data
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Wing166To178
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem excluded : HullExcluded problem :=
  excluded_by_moments (t:=problem) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) binary_valid checked guarded last_radii last_geometry impossible

private theorem checked_rows : (rowsTouching Windows.allWindows 166 178).all
    (fun a => routesRow (massBlock 166 178) a [problem]) := by decide +kernel
theorem all_rows {i : Fin 840} (low : 166 ≤ i.val) (high : i.val ≤ 178)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : RowExcluded i a :=
  block_excludes checked_rows (@excluded) low high member

end Sharp.UniformTail.Wing166To178
#print axioms Sharp.UniformTail.Wing166To178.all_rows
