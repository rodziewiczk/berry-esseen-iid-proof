module

public import UniformTail.Multi241.Strip241Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip241Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip241Hull4.txt"
private theorem count : cells.length = 10 := by decide +kernel
private def lookup (i : Fin 10) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 10) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 10 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(241/840), (121/420)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (13409/100000) (18691/20000) (2283/6250) (64971/100000) (13409/100000) (4403/50000) (3247716338250276107224907965938079966861205503953674213241814014034969/2508027786928728665524065001770761863501802941421878420132575000000000),
      ⟨(225364491/10000000), (120700298966882224856282119/259374247020000000000000000), (9044750000/42633023643), (33440370492383048873654200023610158180024039218958378935101/1543315348709248145811101551222496834793000000000000000000), (221420158273269476964122803931272835235805735379737106914813/6710946676015315090881585237981389166351000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(241/840), (121/420)⟩, ⟨(7570696161468772625729/18177600000000000000000), (1828953387/4000000000)⟩, (11861289/10000000), (141559/100000), (296621/100000)⟩,
   ⟨(4291280003/8888272286), (207168585607/146316270960), (3326477/100000000)⟩, (225364491/10000000), (141593/100000), (9238/3125)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip241Hull4
#print axioms Sharp.UniformTail.Strip241Hull4.hull_noisy
