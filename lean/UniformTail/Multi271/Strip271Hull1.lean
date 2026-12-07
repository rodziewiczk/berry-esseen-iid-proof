module

public import UniformTail.Multi271.Strip271Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip271Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip271Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(271/840), (34/105)⟩ ⟨(-37689/50000), (1693/50000)⟩ (6469/50000) (93277/100000) (18343/50000) (59653/100000) (6469/50000) (9771/100000) (630641966177/525000000000),
      ⟨(45113999/2500000), (701505513879513440419103309/2947948439310000000000000000), (9656000000/42769966491), (105970744427837688785782658478447449361727/4490029586583819893736843750000000000000), (55103506239508281159523270128578791631947/1763335969603922409853500000000000000000)⟩⟩,
    slabs := [⟨⟨(-37689/50000), (1693/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(271/840), (34/105)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (2374421/2500000), (4533/3125), (13449/5000)⟩,
   ⟨(26900637/50000000), (5125951/4000000), (3015949/100000000)⟩, (45113999/2500000), (145107/100000), (16741/6250)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip271Hull1
#print axioms Sharp.UniformTail.Strip271Hull1.hull_noisy
