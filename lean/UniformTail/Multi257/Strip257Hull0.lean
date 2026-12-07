module

public import UniformTail.Multi257.Strip257Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip257Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip257Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(257/840), (43/140)⟩ ⟨(-155511/100000), (-78343/100000)⟩ (2417/25000) (47547/50000) (35363/100000) (30063/50000) (2417/25000) (1383/20000) (191379538231469078540279347155793118139840649942241/153716078177285739487484792917119660241150000000000),
      ⟨(21095149/1250000), (107675781273229917313233701/322916397860000000000000000), (208550000/957114893), (1690989146286143907625035117688455492506339/71179584750869598658193000000000000000000), (79765826850454566006073016380411036209/2401293054977270894440000000000000000)⟩⟩,
    slabs := [⟨⟨(-155511/100000), (-78343/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(257/840), (43/140)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (1110271/1250000), (141233/100000), (69533/25000)⟩,
   ⟨(2754753/5000000), (137909981/100000000), (467043/20000000)⟩, (21095149/1250000), (141301/100000), (55447/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip257Hull0
#print axioms Sharp.UniformTail.Strip257Hull0.hull_noisy
