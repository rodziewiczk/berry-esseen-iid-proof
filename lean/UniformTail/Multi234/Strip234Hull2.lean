module

public import UniformTail.Multi234.Strip234Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip234Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip234Hull2.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(39/140), (47/168)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (6741/50000) (46793/50000) (40549/100000) (33133/50000) (6741/50000) (8611/100000) (12961/9600),
      ⟨(239753571/10000000), (1502316636922982381119103309/2827957522950000000000000000), (8885937500/42599868381), (6947360874522867780248019954351277158385708867217/323457293709763721493362475724500000000000000000), (2206262881255013840036718655170017137995189153479/65609328921226781636795875966500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(39/140), (47/168)⟩, ⟨(69820598821888108729/195220000000000000000), (4793612291/10000000000)⟩, (12618609/10000000), (29943/20000), (151831/50000)⟩,
   ⟨(5839976775/11038291216), (35909331/25000000), (3401659/100000000)⟩, (239753571/10000000), (9361/6250), (30279/10000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip234Hull2
#print axioms Sharp.UniformTail.Strip234Hull2.hull_noisy
