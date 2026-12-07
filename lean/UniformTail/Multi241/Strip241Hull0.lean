module

public import UniformTail.Multi241.Strip241Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip241Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip241Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(241/840), (121/420)⟩ ⟨(-162773/100000), (-20601/25000)⟩ (1993/20000) (2379/2500) (36969/100000) (7913/12500) (1993/20000) (3273/50000) (2418775243681162760927448523614641061093794590586509/1863663951485121016832012422445147995885700000000000),
      ⟨(19423871/1000000), (120700298966882224856282119/259374247020000000000000000), (12650000/60140493), (465967644218515383938564284327439836515353/20859764721332015052231000000000000000000), (246971461618077500031859650537200274276487/7263032102401930763601000000000000000000)⟩⟩,
    slabs := [⟨⟨(-162773/100000), (-20601/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(241/840), (121/420)⟩, ⟨(69820598821888108729/195220000000000000000), (9642064131/20000000000)⟩, (1022309/1000000), (17899/12500), (147039/50000)⟩,
   ⟨(26035021/50000000), (144660177/100000000), (498661/20000000)⟩, (19423871/1000000), (143163/100000), (293253/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip241Hull0
#print axioms Sharp.UniformTail.Strip241Hull0.hull_noisy
