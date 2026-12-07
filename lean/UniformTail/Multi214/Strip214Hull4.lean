module

public import UniformTail.Multi214.Strip214Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip214Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip214Hull4.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(107/420), (43/168)⟩ ⟨(-16871/20000), (-879/25000)⟩ (1599/12500) (47119/50000) (2677/6250) (68413/100000) (1599/12500) (7193/100000) (54624264650315753961657420179441394768369215868123452531542967/38968425484260655980649728770410915252504575080115520000000000),
      ⟨(33883897/1250000), (2060633880893776403119103309/2749289681250000000000000000), (8398437500/42594197121), (121776329638314549939530402407534110164076797125361/6140322752518820841698168729521875000000000000000), (47701454303825535716116797683610804370840274368981/1352436978523313393077292296678125000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(107/420), (43/168)⟩, ⟨(72694968610474829089/195220000000000000000), (9421889037/20000000000)⟩, (1783363/1250000), (76839/50000), (160911/50000)⟩,
   ⟨(68677934951/142389264992), (154566329/100000000), (3414519/100000000)⟩, (33883897/1250000), (19229/12500), (32163/10000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip214Hull4
#print axioms Sharp.UniformTail.Strip214Hull4.hull_noisy
