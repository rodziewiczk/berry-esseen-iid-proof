module

public import UniformTail.Multi224.Strip224Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip224Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip224Hull6.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(4/15), (15/56)⟩ ⟨(-981/50000), (131861/100000)⟩ (5857/50000) (47303/50000) (40493/100000) (8401/12500) (5857/50000) (6933/100000) (247544017423266247801057943164276440310308237769/181972527668872646735696377999291115220800000000),
      ⟨(59673281/2500000), (196719021295375488013233701/309989919260000000000000000), (80078125/395887562), (113732832597360026691447012058237452653/5576026263303438441800000000000000000), (4030651948500498641127894188434795737889/116949967966407174207000000000000000000)⟩⟩,
    slabs := [⟨⟨(-981/50000), (131861/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(4/15), (15/56)⟩, ⟨(711859244714668009/1952200000000000000), (9560506209/20000000000)⟩, (3140699/2500000), (29863/20000), (313697/100000)⟩,
   ⟨(23683449/50000000), (75389819/50000000), (380993/12500000)⟩, (59673281/2500000), (5973/4000), (312223/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip224Hull6
#print axioms Sharp.UniformTail.Strip224Hull6.hull_noisy
