module

public import UniformTail.Multi242.Strip242Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip242Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip242Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(121/420), (81/280)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (13079/100000) (18729/20000) (39167/100000) (404/625) (13079/100000) (8713/100000) (12961/9600),
      ⟨(111430383/5000000), (144848761108296085813233701/317401559580000000000000000), (16790625/79020977), (205078857383405723781917164951842892887276063207047/9271331628907414850359853263259000000000000000000), (10027535007759124593175657526090547693146055383/301999737854673055502321877000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(121/420), (81/280)⟩, ⟨(69820598821888108729/195220000000000000000), (9614598189/20000000000)⟩, (5864757/5000000), (147539/100000), (18463/6250)⟩,
   ⟨(5946544055/11038291216), (70190069/50000000), (161981/5000000)⟩, (111430383/5000000), (73733/50000), (29441/10000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip242Hull2
#print axioms Sharp.UniformTail.Strip242Hull2.hull_noisy
