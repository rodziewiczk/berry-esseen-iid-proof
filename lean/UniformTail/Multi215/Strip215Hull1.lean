module

public import UniformTail.Multi215.Strip215Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip215Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip215Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/168), (9/35)⟩ ⟨(-16871/20000), (-8787/20000)⟩ (13241/100000) (18799/20000) (21621/50000) (69357/100000) (13241/100000) (7621/100000) (11361/8000),
      ⟨(275051543/10000000), (225625249546415189113233701/305941170850000000000000000), (468000000/2363763773), (2098787569360026359133072026371709108928403511/104024470418332447890867269750000000000000000), (371397539585503683548411164802120101660444182747/10594123108831311980276190472250000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-8787/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/168), (9/35)⟩, ⟨(55044655165024084567/142211000692800000000), (2288990907/5000000000)⟩, (14476397/10000000), (19329/12500), (32379/10000)⟩,
   ⟨(17969397647/35325482320), (153433661/100000000), (1759923/50000000)⟩, (275051543/10000000), (154703/100000), (16141/5000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip215Hull1
#print axioms Sharp.UniformTail.Strip215Hull1.hull_noisy
