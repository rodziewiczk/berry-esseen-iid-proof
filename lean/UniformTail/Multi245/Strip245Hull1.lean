module

public import UniformTail.Multi245.Strip245Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip245Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip245Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(7/24), (41/140)⟩ ⟨(-40449/50000), (-147/50000)⟩ (5619/50000) (5901/6250) (17863/50000) (61247/100000) (5619/50000) (1897/25000) (11207359993797455918404848215858070615941028783584861292713711/8730965535257420952705525795374269896804159729592400000000000),
      ⟨(202038153/10000000), (136974002451282852113233701/318551408770000000000000000), (33825000/158798269), (21827413838143552381763814488435674742010399323981/956873277771547875570390084962625000000000000000), (17912736695257637049509782108877887156541172893/530199346093009640672412661860000000000000000)⟩⟩,
    slabs := [⟨⟨(-40449/50000), (-147/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(7/24), (41/140)⟩, ⟨(207323360697569219403/518440000000000000000), (9642064131/20000000000)⟩, (10633587/10000000), (1757/1250), (143197/50000)⟩,
   ⟨(4878202327/9144766935), (141105519/100000000), (277657/10000000)⟩, (202038153/10000000), (35151/25000), (142961/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip245Hull1
#print axioms Sharp.UniformTail.Strip245Hull1.hull_noisy
