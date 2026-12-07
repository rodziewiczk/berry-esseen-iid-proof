module

public import UniformTail.Multi217.Strip217Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip217Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip217Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(31/120), (109/420)⟩ ⟨(-20649/12500), (-41833/50000)⟩ (2301/25000) (95809/100000) (39409/100000) (33583/50000) (2301/25000) (2643/50000) (6938073880547249472386991375961491390883016993541731/4979643081049294086843401850772467289385700000000000),
      ⟨(115852937/5000000), (1971274220000657299819103309/2761752161700000000000000000), (4237375000/21507857973), (1195114790347781899229242681953668567593/58102797932310691508760000000000000000), (45602468295179776700700494968147099574983/1273243696210287076779000000000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-41833/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(31/120), (109/420)⟩, ⟨(711859244714668009/1952200000000000000), (596849923/1250000000)⟩, (6097523/5000000), (146933/100000), (319091/100000)⟩,
   ⟨(12208163/25000000), (78684779/50000000), (1229347/50000000)⟩, (115852937/5000000), (146987/100000), (9942/3125)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip217Hull0
#print axioms Sharp.UniformTail.Strip217Hull0.hull_noisy
