module

public import UniformTail.Multi233.Strip233Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip233Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip233Hull5.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(233/840), (39/140)⟩ ⟨(-16571/20000), (-1599/100000)⟩ (2747/20000) (93503/100000) (40839/100000) (66557/100000) (2747/20000) (8651/100000) (11361/8000),
      ⟨(242062337/10000000), (169793525149335786913233701/313807265730000000000000000), (49237500/236493551), (49936014342468746592205919088698295639047/2365536834754833670930125000000000000000), (12540003556947938349425429327565629720699/374147219257488949135500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16571/20000), (-1599/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(233/840), (39/140)⟩, ⟨(711859244714668009/1952200000000000000), (9560506209/20000000000)⟩, (12740123/10000000), (75143/50000), (304851/100000)⟩,
   ⟨(31967808259/62761453146), (17981393/12500000), (173601/5000000)⟩, (242062337/10000000), (37573/25000), (303973/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip233Hull5
#print axioms Sharp.UniformTail.Strip233Hull5.hull_noisy
