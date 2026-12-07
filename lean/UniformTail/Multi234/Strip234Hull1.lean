module

public import UniformTail.Multi234.Strip234Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip234Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip234Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(39/140), (47/168)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (10951/100000) (18939/20000) (7219/20000) (62291/100000) (10951/100000) (871/12500) (11496756283326538747880880261186150658168436662126729289921/8690051237406234218468393310263535183900994890366000000000),
      ⟨(108755943/5000000), (1502316636922982381119103309/2827957522950000000000000000), (8885937500/42873665877), (482780624300346345470466295014640843550055271687/21880711622480596322108552716500000000000000000), (1767203269509526157272898336166782580416370298741/50963780897135897660964761596125000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(39/140), (47/168)⟩, ⟨(208638687300923246667/531884000000000000000), (9595314011/20000000000)⟩, (5723997/5000000), (140433/100000), (295361/100000)⟩,
   ⟨(2343247799/4528877805), (146536911/100000000), (2780803/100000000)⟩, (108755943/5000000), (140473/100000), (295029/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip234Hull1
#print axioms Sharp.UniformTail.Strip234Hull1.hull_noisy
