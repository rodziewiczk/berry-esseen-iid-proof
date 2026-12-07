module

public import UniformTail.Middle.Mass307To313Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass307To313
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass307To313.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(307/840), (157/420)⟩ ⟨(-68111/50000), (106311/100000)⟩ (10571/100000) (18819/20000) (7161/20000) (6663/12500) (10571/100000) (4731/50000) (923397013619/840000000000),
      ⟨(127310051/10000000), (157591622860845994219103309/3048028051320000000000000000), (5161375000/21538112337), (583240228550485191833410094189610641147131/21896714235528065425674000000000000000000), (648637752775687361788264505314944331693279/21798353815570863685434000000000000000000)⟩⟩,
    slabs := [⟨⟨(-68111/50000), (106311/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(307/840), (157/420)⟩, ⟨(67521102991018732441/195220000000000000000), (9867805981/20000000000)⟩, (6700529/10000000), (14779/10000), (237241/100000)⟩,
   ⟨(62889477/100000000), (1157987/1000000), (1160743/50000000)⟩, (127310051/10000000), (147799/100000), (236803/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 307 313).all
    (fun a => routesRow (massBlock 307 313) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 307 ≤ i.val) (high : i.val ≤ 313)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass307To313
#print axioms Sharp.UniformTail.Mass307To313.all_noisy_rows
