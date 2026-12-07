module

public import UniformTail.Multi215.Strip215Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip215Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip215Hull3.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/168), (9/35)⟩ ⟨(-16871/20000), (-879/25000)⟩ (133/1250) (95177/100000) (10091/25000) (8247/12500) (133/1250) (5991/100000) (5666567767933261317017664794722798296732384576837905367/4046829929927576745354588409130282549928799459375000000),
      ⟨(6242393/250000), (225625249546415189113233701/305941170850000000000000000), (62400000/317363543), (16834812508498719260675087781981975407703805751/831334207407240465392387808500000000000000000), (147078376073317097386114528801307058434152434987/4089325560276458536726000578500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/168), (9/35)⟩, ⟨(12464239763474588983341/32852111814400000000000), (9335844077/20000000000)⟩, (328547/250000), (148667/100000), (39563/12500)⟩,
   ⟨(2176487537/4486132475), (156637253/100000000), (569579/20000000)⟩, (6242393/250000), (148751/100000), (316317/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip215Hull3
#print axioms Sharp.UniformTail.Strip215Hull3.hull_noisy
