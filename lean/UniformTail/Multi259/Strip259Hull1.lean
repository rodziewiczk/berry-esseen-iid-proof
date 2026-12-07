module

public import UniformTail.Multi259.Strip259Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip259Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip259Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(37/120), (13/42)⟩ ⟨(-9793/12500), (44/3125)⟩ (12799/100000) (9351/10000) (37397/100000) (15411/25000) (12799/100000) (371/4000) (86696077441/70000000000),
      ⟨(196157577/10000000), (928215838521989853619103309/2912473175850000000000000000), (9425000000/42752490543), (2308126560401154831927956562653140622097221657/98817589083533259352313798100000000000000000), (343954507745786057657624113280002277116506620659/10671062045387316061497988142625000000000000000)⟩⟩,
    slabs := [⟨⟨(-9793/12500), (44/3125)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(37/120), (13/42)⟩, ⟨(108422066389888108729/300964273344000000000), (9705132011/20000000000)⟩, (10324083/10000000), (145291/100000), (279099/100000)⟩,
   ⟨(5208148025/9323442044), (133222557/100000000), (3055577/100000000)⟩, (196157577/10000000), (36329/25000), (278347/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip259Hull1
#print axioms Sharp.UniformTail.Strip259Hull1.hull_noisy
