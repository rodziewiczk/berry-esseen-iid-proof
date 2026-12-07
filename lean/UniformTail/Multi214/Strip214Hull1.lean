module

public import UniformTail.Multi214.Strip214Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip214Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip214Hull1.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(107/420), (43/168)⟩ ⟨(-16871/20000), (-4009/6250)⟩ (10877/100000) (11883/12500) (20467/50000) (13527/20000) (10877/100000) (6203/100000) (11361/8000),
      ⟨(63964621/2500000), (2060633880893776403119103309/2749289681250000000000000000), (2099609375/10703263158), (7972476741163996149602049260184171802248031686089/389638716644856429527476918837500000000000000000), (9581936759411673749145376262803040863292932435111/267052547449725419178650718506250000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-4009/6250)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(107/420), (43/168)⟩, ⟨(55044655165024084567/142211000692800000000), (2288990907/5000000000)⟩, (3366559/2500000), (18737/12500), (64293/20000)⟩,
   ⟨(17969397647/35325482320), (78415961/50000000), (364781/12500000)⟩, (63964621/2500000), (74971/50000), (160349/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip214Hull1
#print axioms Sharp.UniformTail.Strip214Hull1.hull_noisy
