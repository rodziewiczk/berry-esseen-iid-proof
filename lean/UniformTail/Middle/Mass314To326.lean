module

public import UniformTail.Middle.Mass314To326Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass314To326
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass314To326.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(157/420), (109/280)⟩ ⟨(-4133/3125), (53621/50000)⟩ (2653/25000) (94047/100000) (37177/100000) (53367/100000) (2653/25000) (4941/50000) (430293597941/400000000000),
      ⟨(4831529/400000), (838474124658393579248189/37923534180000000000000000), (232987500/957507089), (3694188318900631512737296294041119399789/138178537438730910471000000000000000000), (95559862852130248675982627576420232667/3328693433930869842600000000000000000)⟩⟩,
    slabs := [⟨⟨(-4133/3125), (53621/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(157/420), (109/280)⟩, ⟨(67521102991018732441/195220000000000000000), (9895035673/20000000000)⟩, (254291/400000), (151183/100000), (232517/100000)⟩,
   ⟨(64210739/100000000), (111645793/100000000), (459039/20000000)⟩, (4831529/400000), (30229/20000), (231993/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 314 326).all
    (fun a => routesRow (massBlock 314 326) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 314 ≤ i.val) (high : i.val ≤ 326)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass314To326
#print axioms Sharp.UniformTail.Mass314To326.all_noisy_rows
