module

public import UniformTail.Multi258.Strip258Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip258Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip258Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/140), (37/120)⟩ ⟨(-19347/12500), (-78343/100000)⟩ (191/2000) (47569/50000) (35171/100000) (7479/12500) (191/2000) (3433/50000) (298033419671/240000000000),
      ⟨(41614617/2500000), (135505556331147079245586187/415624530150000000000000000), (47984375/219819564), (12058852105516325190168464403283594096357/504745982762667023984250000000000000000), (1741132750885728849006427237786110361/52399743215879586900000000000000000)⟩⟩,
    slabs := [⟨⟨(-19347/12500), (-78343/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/140), (37/120)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (2190243/2500000), (140929/100000), (276841/100000)⟩,
   ⟨(55392881/100000000), (68811737/50000000), (143901/6250000)⟩, (41614617/2500000), (28203/20000), (2761/1000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip258Hull0
#print axioms Sharp.UniformTail.Strip258Hull0.hull_noisy
