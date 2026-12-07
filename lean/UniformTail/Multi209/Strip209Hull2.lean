module

public import UniformTail.Multi209.Strip209Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip209Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip209Hull2.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(209/840), (1/4)⟩ ⟨(-16871/20000), (-879/25000)⟩ (1439/12500) (759/800) (5289/12500) (67699/100000) (1439/12500) (1253/20000) (28385095346766689531529336463047500110454125548985647125971/19905378125345434091986442591639372626948232385396250000000),
      ⟨(33883897/1250000), (11714117862163888405392081/14433756730000000000000000), (9375000/48434863), (15924302500276347273589154073311498101558585908317/810378887476032152980671654060500000000000000000), (223617646959569089852319617495305387327048199731/6192548915666233660191480731500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(209/840), (1/4)⟩, ⟨(72694968610474829089/195220000000000000000), (9335844077/20000000000)⟩, (1783363/1250000), (76373/50000), (64987/20000)⟩,
   ⟨(2120494236/4444136143), (7940311/5000000), (1565137/50000000)⟩, (33883897/1250000), (76363/50000), (6487/2000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip209Hull2
#print axioms Sharp.UniformTail.Strip209Hull2.hull_noisy
