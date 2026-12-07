module

public import UniformTail.Multi214.Strip214Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip214Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip214Hull3.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(107/420), (43/168)⟩ ⟨(-1373/3125), (-879/25000)⟩ (6691/50000) (18787/20000) (10777/25000) (68871/100000) (6691/50000) (7643/100000) (11361/8000),
      ⟨(139412557/5000000), (2060633880893776403119103309/2749289681250000000000000000), (2099609375/10631818953), (175263789408474835031574110677089482349716117057/8705433939367410738051413793750000000000000000), (9517688207990561218351685934940600968812899812383/270004766204515389313153856456250000000000000000)⟩⟩,
    slabs := [⟨⟨(-1373/3125), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(107/420), (43/168)⟩, ⟨(55044655165024084567/142211000692800000000), (2288990907/5000000000)⟩, (7337503/5000000), (77163/50000), (1613/500)⟩,
   ⟨(17969397647/35325482320), (9610259/6250000), (891567/25000000)⟩, (139412557/5000000), (38583/25000), (40301/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip214Hull3
#print axioms Sharp.UniformTail.Strip214Hull3.hull_noisy
