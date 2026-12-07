module

public import UniformTail.Multi227.Strip227Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip227Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip227Hull4.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(227/840), (19/70)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (13311/100000) (2931/3125) (20603/50000) (67163/100000) (13311/100000) (507/6250) (11361/8000),
      ⟨(124846359/5000000), (62507924856120751437744567/103762549450000000000000000), (323000000/1577452247), (542301229404493197665878564677535801357015577140607/26067391572444084107799683852868250000000000000000), (45014264171590841228921681107489837278809477871621/1318574382640182826685759562158500000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(227/840), (19/70)⟩, ⟨(711859244714668009/1952200000000000000), (4767213923/10000000000)⟩, (6570861/5000000), (150861/100000), (309613/100000)⟩,
   ⟨(9108981389/18002740702), (29454267/20000000), (3421291/100000000)⟩, (124846359/5000000), (150781/100000), (309433/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip227Hull4
#print axioms Sharp.UniformTail.Strip227Hull4.hull_noisy
