module

public import UniformTail.Multi215.Strip215Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip215Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip215Hull2.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/168), (9/35)⟩ ⟨(-1373/3125), (-879/25000)⟩ (2681/20000) (93911/100000) (8591/20000) (68687/100000) (2681/20000) (77/1000) (11361/8000),
      ⟨(276722973/10000000), (225625249546415189113233701/305941170850000000000000000), (936000000/4725470771), (65743540380462988500195615905419021670153233051/3257031335842920462594801926375000000000000000), (68943908464552773347002637412900626044889833279/1961933245276879712365717171500000000000000000)⟩⟩,
    slabs := [⟨⟨(-1373/3125), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/168), (9/35)⟩, ⟨(55044655165024084567/142211000692800000000), (2288990907/5000000000)⟩, (14564367/10000000), (30807/20000), (160911/50000)⟩,
   ⟨(17969397647/35325482320), (153212081/100000000), (3561821/100000000)⟩, (276722973/10000000), (19253/12500), (160623/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip215Hull2
#print axioms Sharp.UniformTail.Strip215Hull2.hull_noisy
