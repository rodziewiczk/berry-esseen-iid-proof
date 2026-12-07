module

public import UniformTail.Multi211.Strip211Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip211Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip211Hull2.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(211/840), (53/210)⟩ ⟨(-16871/20000), (-879/25000)⟩ (12869/100000) (94211/100000) (8669/20000) (3467/5000) (12869/100000) (3617/50000) (139693/96000),
      ⟨(224941/8000), (2151974273891895506419103309/2736585464130000000000000000), (1664200000/8514379503), (68997229529624474260091943999384954883830608002927/3447443042605822291841302919779500000000000000000), (11936653465412398626580833033827312007468707831167/335243781943139836999488524606100000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(211/840), (53/210)⟩, ⟨(55044655165024084567/142211000692800000000), (2288990907/5000000000)⟩, (11839/8000), (38719/25000), (16307/5000)⟩,
   ⟨(17969397647/35325482320), (155991383/100000000), (693017/20000000)⟩, (224941/8000), (154857/100000), (40743/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip211Hull2
#print axioms Sharp.UniformTail.Strip211Hull2.hull_noisy
