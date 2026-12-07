module

public import UniformTail.Multi210.Strip210Hull8Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip210Hull8
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip210Hull8.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(1/4), (211/840)⟩ ⟨(-16871/20000), (-879/25000)⟩ (2637/20000) (47039/50000) (20359/50000) (17357/25000) (2637/20000) (7277/100000) (71527/48000),
      ⟨(14172537/500000), (2182861234247935207519103309/2732296424760000000000000000), (8294937500/42530964777), (15560186888550400933198446526660158019/798943884854116957200000000000000000), (298749415166257346337717476583582532970027/8466027424948033813026000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(1/4), (211/840)⟩, ⟨(19521102991018732441/48805000000000000000), (441568529/1000000000)⟩, (745923/500000), (148807/100000), (164077/50000)⟩,
   ⟨(1984932695/4336978452), (9048312719/5782637936), (3557903/100000000)⟩, (14172537/500000), (18601/12500), (163383/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip210Hull8
#print axioms Sharp.UniformTail.Strip210Hull8.hull_noisy
