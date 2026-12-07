module

public import UniformTail.Multi241.Strip241Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip241Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip241Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(241/840), (121/420)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (13163/100000) (46811/50000) (2461/6250) (64867/100000) (13163/100000) (4367/50000) (12961/9600),
      ⟨(225293317/10000000), (120700298966882224856282119/259374247020000000000000000), (411125000/1939050099), (336763339157856038070477132591110898905577400094213/15273699336829379144645051945091000000000000000000), (15502981359156978731745891641903012327438308180037/466550080093532049951455228571000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(241/840), (121/420)⟩, ⟨(69820598821888108729/195220000000000000000), (9614598189/20000000000)⟩, (11857543/10000000), (36971/25000), (296823/100000)⟩,
   ⟨(5946544055/11038291216), (70369327/50000000), (1633671/50000000)⟩, (225293317/10000000), (147821/100000), (295481/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip241Hull2
#print axioms Sharp.UniformTail.Strip241Hull2.hull_noisy
