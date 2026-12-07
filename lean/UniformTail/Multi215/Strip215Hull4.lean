module

public import UniformTail.Multi215.Strip215Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip215Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip215Hull4.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/168), (9/35)⟩ ⟨(-16871/20000), (-879/25000)⟩ (6519/50000) (47057/50000) (42921/100000) (68613/100000) (6519/50000) (7383/100000) (139693/96000),
      ⟨(135464927/5000000), (225625249546415189113233701/305941170850000000000000000), (72000000/363852881), (72259028096887827180735950608180306468849553939/3639468624317499118446134777125000000000000000), (3695033963868848411664948621269848547352060209177/105379338542720591716845437891750000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/168), (9/35)⟩, ⟨(72694968610474829089/195220000000000000000), (9421889037/20000000000)⟩, (7129733/5000000), (15387/10000), (80453/25000)⟩,
   ⟨(68677934951/142389264992), (19218061/12500000), (3467603/100000000)⟩, (135464927/5000000), (154023/100000), (80309/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip215Hull4
#print axioms Sharp.UniformTail.Strip215Hull4.hull_noisy
