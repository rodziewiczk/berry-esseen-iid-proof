module

public import UniformTail.Multi245.Strip245Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip245Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip245Hull4.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(7/24), (41/140)⟩ ⟨(-40449/50000), (-147/50000)⟩ (3231/25000) (46793/50000) (34831/100000) (63973/100000) (3231/25000) (8731/100000) (6777263782605483328672215235220500626517876654060331231437/5287645333278518357149906803956067890361415959800000000000),
      ⟨(21680273/1000000), (136974002451282852113233701/318551408770000000000000000), (1014750000/4744176521), (26438226666392591785749534019780339451807079799/1182367806021139332482746032650000000000000000), (45839900725172051522828618146270019589476198584549/1384850973923950496040971116786500000000000000000)⟩⟩,
    slabs := [⟨⟨(-40449/50000), (-147/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(7/24), (41/140)⟩, ⟨(5615295677745239086683/13297100000000000000000), (1828953387/4000000000)⟩, (1141067/1000000), (34587/25000), (292039/100000)⟩,
   ⟨(9851109/20000000), (207168585607/146316270960), (3180071/100000000)⟩, (21680273/1000000), (138377/100000), (36403/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip245Hull4
#print axioms Sharp.UniformTail.Strip245Hull4.hull_noisy
