module

public import UniformTail.Multi241.Strip241Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip241Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip241Hull6.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(241/840), (121/420)⟩ ⟨(-13/1000), (61873/50000)⟩ (5523/50000) (1893/2000) (37621/100000) (1988/3125) (5523/50000) (7221/100000) (239894348334613341849708004153003184705936835984613/184957862445793135385884119548976051380150000000000),
      ⟨(101802969/5000000), (120700298966882224856282119/259374247020000000000000000), (4522375000/21442197483), (3699157248915862707717682390979521027603/168189515182025703219000000000000000000), (2031542323606609447706532179210543276263/60382396730161493337000000000000000000)⟩⟩,
    slabs := [⟨⟨(-13/1000), (61873/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(241/840), (121/420)⟩, ⟨(69820598821888108729/195220000000000000000), (9642064131/20000000000)⟩, (5358051/5000000), (14439/10000), (58939/20000)⟩,
   ⟨(50887107/100000000), (8959513/6250000), (1378237/50000000)⟩, (101802969/5000000), (144389/100000), (58707/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip241Hull6
#print axioms Sharp.UniformTail.Strip241Hull6.hull_noisy
