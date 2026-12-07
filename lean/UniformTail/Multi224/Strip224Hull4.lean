module

public import UniformTail.Multi224.Strip224Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip224Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip224Hull4.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(4/15), (15/56)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (2701/20000) (93719/100000) (38859/100000) (67971/100000) (2701/20000) (4067/50000) (11361/8000),
      ⟨(258415181/10000000), (196719021295375488013233701/309989919260000000000000000), (320312500/1576207451), (30428636097424682310284381923873394141627/1466945435859405991027000000000000000000), (36078359069531529900382906289782052873/1047586477034439578600000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(4/15), (15/56)⟩, ⟨(791596175977611589143/1926800000000000000000), (8968611613/20000000000)⟩, (13600799/10000000), (145279/100000), (62897/20000)⟩,
   ⟨(2153232023/4428427418), (106898844781/70854838688), (3497503/100000000)⟩, (258415181/10000000), (29071/20000), (31319/10000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip224Hull4
#print axioms Sharp.UniformTail.Strip224Hull4.hull_noisy
