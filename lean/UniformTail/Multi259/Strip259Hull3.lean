module

public import UniformTail.Multi259.Strip259Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip259Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip259Hull3.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(37/120), (13/42)⟩ ⟨(1407/100000), (11571/10000)⟩ (10209/100000) (94793/100000) (17671/50000) (7479/12500) (10209/100000) (3679/50000) (86696077441/70000000000),
      ⟨(21405077/1250000), (928215838521989853619103309/2912473175850000000000000000), (188500000/860370273), (72132165700483280127748548725507225589673/3036467759275533640895250000000000000000), (534814350439907302983279476923591522343/16225465823752496411100000000000000000)⟩⟩,
    slabs := [⟨⟨(1407/100000), (11571/10000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(37/120), (13/42)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (1126583/1250000), (14131/10000), (276077/100000)⟩,
   ⟨(54809003/100000000), (68190309/50000000), (49047/2000000)⟩, (21405077/1250000), (141377/100000), (13767/5000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip259Hull3
#print axioms Sharp.UniformTail.Strip259Hull3.hull_noisy
