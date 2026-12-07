module

public import UniformTail.Multi218.Strip218Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip218Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip218Hull6.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(109/420), (73/280)⟩ ⟨(-83667/100000), (-107/5000)⟩ (14013/100000) (93609/100000) (39989/100000) (69277/100000) (14013/100000) (1607/20000) (11361/8000),
      ⟨(27144179/1000000), (71923252928133985137744567/102439006250000000000000000), (52468750/262189837), (2492175224103843949479783609102636838298968546439/126416534108508268670323664465625000000000000000), (26739812371567433920156112904050543313528054024517/777722916026020415602575289490625000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(109/420), (73/280)⟩, ⟨(19521102991018732441/48805000000000000000), (4449664531/10000000000)⟩, (1428641/1000000), (147277/100000), (321079/100000)⟩,
   ⟨(41086036066/92195105625), (108326923545/71194632496), (1842683/50000000)⟩, (27144179/1000000), (36851/25000), (160061/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip218Hull6
#print axioms Sharp.UniformTail.Strip218Hull6.hull_noisy
