module

public import UniformTail.Multi213.Strip213Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip213Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip213Hull3.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(71/280), (107/420)⟩ ⟨(-12829/20000), (-8787/20000)⟩ (13101/100000) (94081/100000) (4323/10000) (34593/50000) (13101/100000) (149/2000) (11361/8000),
      ⟨(34816341/1250000), (2090860597214816104219103309/2745081966060000000000000000), (2093187500/10638635931), (137693600329540146570053700491802879164462589987089/6851550853156304126488348329099000000000000000000), (2577819654628079217478751620081325701322745228497/72936896335362841858815381279000000000000000000)⟩⟩,
    slabs := [⟨⟨(-12829/20000), (-8787/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(71/280), (107/420)⟩, ⟨(55044655165024084567/142211000692800000000), (2288990907/5000000000)⟩, (1832439/1250000), (154617/100000), (324569/100000)⟩,
   ⟨(17969397647/35325482320), (38661249/25000000), (876109/25000000)⟩, (34816341/1250000), (4832/3125), (64797/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip213Hull3
#print axioms Sharp.UniformTail.Strip213Hull3.hull_noisy
