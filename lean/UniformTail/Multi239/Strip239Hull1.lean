module

public import UniformTail.Multi239.Strip239Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip239Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip239Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(239/840), (2/7)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (1079/10000) (94757/100000) (37061/100000) (62597/100000) (1079/10000) (7037/100000) (25290128879351818327790891370467488959698992126133537545187/19380158857889740245656169076429333009923147708618375000000),
      ⟨(206816083/10000000), (152943601110309319513233701/316227766050000000000000000), (4000000/19069379), (171599241521098152436691361858994900323949/7680544907863587921535500000000000000000), (61840546116660137203439180137316363447/1805173963427786311500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(239/840), (2/7)⟩, ⟨(208638687300923246667/531884000000000000000), (4814639277/10000000000)⟩, (10885057/10000000), (143027/100000), (146481/50000)⟩,
   ⟨(4800778561/9035079030), (144497319/100000000), (10829/400000)⟩, (206816083/10000000), (143043/100000), (146317/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip239Hull1
#print axioms Sharp.UniformTail.Strip239Hull1.hull_noisy
