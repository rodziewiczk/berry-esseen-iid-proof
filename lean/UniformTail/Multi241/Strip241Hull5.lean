module

public import UniformTail.Multi241.Strip241Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip241Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip241Hull5.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(241/840), (121/420)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (13261/100000) (46793/50000) (493/1250) (16221/25000) (13261/100000) (8739/100000) (132971/96000),
      ⟨(224995549/10000000), (120700298966882224856282119/259374247020000000000000000), (9044750000/42648717951), (19305114883711094788738816616396526051/883804641758595335240000000000000000), (2706139224513455654746969541183146857508837/81644894602698664487019000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(241/840), (121/420)⟩, ⟨(69820598821888108729/195220000000000000000), (4793612291/10000000000)⟩, (11841871/10000000), (1479/1000), (148243/50000)⟩,
   ⟨(49937813645/95103890574), (70321923/50000000), (3290889/100000000)⟩, (224995549/10000000), (147943/100000), (147741/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip241Hull5
#print axioms Sharp.UniformTail.Strip241Hull5.hull_noisy
