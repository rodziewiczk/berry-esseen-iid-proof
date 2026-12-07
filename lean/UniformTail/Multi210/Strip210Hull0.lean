module

public import UniformTail.Multi210.Strip210Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip210Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip210Hull0.txt"
private theorem count : cells.length = 2 := by decide +kernel
private def lookup (i : Fin 2) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 2) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 2 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(1/4), (211/840)⟩ ⟨(-165169/100000), (-42177/50000)⟩ (8157/100000) (12043/12500) (9891/25000) (67741/100000) (8157/100000) (451/10000) (593250451540746851756270628535373191221822715652427/415858968903390421930020842538011876779450000000000),
      ⟨(118900233/5000000), (2182861234247935207519103309/2732296424760000000000000000), (829493750/4311593937), (8317182514250916971309585622714804707209/409993672554686920014000000000000000000), (529958990542634374457990680535317524199/14444207497813550562000000000000000000)⟩⟩,
    slabs := [⟨⟨(-165169/100000), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(1/4), (211/840)⟩, ⟨(711859244714668009/1952200000000000000), (1188112279/2500000000)⟩, (6257907/5000000), (1839/1250), (163071/50000)⟩,
   ⟨(24370269/50000000), (81186519/50000000), (223143/10000000)⟩, (118900233/5000000), (147197/100000), (8129/2500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip210Hull0
#print axioms Sharp.UniformTail.Strip210Hull0.hull_noisy
