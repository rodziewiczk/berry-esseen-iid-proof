module

public import UniformTail.Multi257.Strip257Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip257Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip257Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(257/840), (43/140)⟩ ⟨(-9793/12500), (44/3125)⟩ (12743/100000) (93573/100000) (37463/100000) (61863/100000) (12743/100000) (9123/100000) (42083/32000),
      ⟨(49411267/2500000), (107675781273229917313233701/322916397860000000000000000), (521375000/2375148727), (8257371669112267174729513986922481694481/356931476624911826253000000000000000000), (298615518199422386651037915148666952458081/9240976434451563441871000000000000000000)⟩⟩,
    slabs := [⟨⟨(-9793/12500), (44/3125)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(257/840), (43/140)⟩, ⟨(1071859244714668009/3050312500000000000), (9675316699/20000000000)⟩, (2600593/2500000), (29051/20000), (56197/20000)⟩,
   ⟨(53221897327/96874919358), (67075521/50000000), (1527577/50000000)⟩, (49411267/2500000), (7263/5000), (279919/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip257Hull2
#print axioms Sharp.UniformTail.Strip257Hull2.hull_noisy
