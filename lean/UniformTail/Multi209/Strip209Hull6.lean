module

public import UniformTail.Multi209.Strip209Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip209Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip209Hull6.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(209/840), (1/4)⟩ ⟨(-1373/3125), (-879/25000)⟩ (13327/100000) (94019/100000) (20193/50000) (34209/50000) (13327/100000) (227/3125) (5136922969613948729387588549648409753713342641908396929061/3611992839179646548554850224071567148547700176965000000000),
      ⟨(143215901/5000000), (11714117862163888405392081/14433756730000000000000000), (9375000/48197039), (70072661080085143041964094346988402681825383433121/3630629373722915260987485392069500000000000000000), (348095650946458752584071843407032336277955248471/9829496359017612934689978414500000000000000000)⟩⟩,
    slabs := [⟨⟨(-1373/3125), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(209/840), (1/4)⟩, ⟨(241729493761131127087/598674639737600000000), (441568529/1000000000)⟩, (7537679/5000000), (29577/20000), (81541/25000)⟩,
   ⟨(3902693041/8724690215), (19558951/12500000), (1802961/50000000)⟩, (143215901/5000000), (29597/20000), (162591/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip209Hull6
#print axioms Sharp.UniformTail.Strip209Hull6.hull_noisy
