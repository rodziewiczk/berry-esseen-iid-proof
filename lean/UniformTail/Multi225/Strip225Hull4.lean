module

public import UniformTail.Multi225.Strip225Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip225Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip225Hull4.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(15/56), (113/420)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (337/2500) (93681/100000) (7353/20000) (13553/20000) (337/2500) (8183/100000) (11361/8000),
      ⟨(128705601/5000000), (1742665370132339691019103309/2793828019500000000000000000), (8672750000/42564459609), (29764696229309128365682631739559105184901786029/1417694678479548407207726247000000000000000000), (244619050954233456027771942697472420409602061883139/7072570970272444520820646048521000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(15/56), (113/420)⟩, ⟨(19521102991018732441/48805000000000000000), (4449664531/10000000000)⟩, (6773979/5000000), (140781/100000), (312973/100000)⟩,
   ⟨(14789831689/31042533550), (108326923545/71194632496), (3481951/100000000)⟩, (128705601/5000000), (140787/100000), (39007/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip225Hull4
#print axioms Sharp.UniformTail.Strip225Hull4.hull_noisy
