module

public import UniformTail.Middle.Mass327To353Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass327To353
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass327To353.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(109/280), (59/140)⟩ ⟨(-157/125), (10773/10000)⟩ (2433/25000) (2954/3125) (39447/100000) (53149/100000) (9717/100000) (2433/25000) (726309468901/700000000000),
      ⟨(53361101/5000000), (0), (298687500/1199796703), (6843201821021907657521762114571120629/250276314143637633625000000000000000), (6092999184426097962111642205926767506509/223177863663238216319500000000000000000)⟩⟩,
    slabs := [⟨⟨(-157/125), (10773/10000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(109/280), (59/140)⟩, ⟨(3750094255002676063/10564199485300000000), (4971524029/10000000000)⟩, (2808479/5000000), (157017/100000), (2781/1250)⟩,
   ⟨(67908071/100000000), (5308884502/4971524029), (514353/25000000)⟩, (53361101/5000000), (157081/100000), (2781/1250)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 327 353).all
    (fun a => routesRow (massBlock 327 353) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 327 ≤ i.val) (high : i.val ≤ 353)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass327To353
#print axioms Sharp.UniformTail.Mass327To353.all_noisy_rows
