module

public import UniformTail.Multi212.Strip212Hull9Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip212Hull9
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip212Hull9.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(53/210), (71/280)⟩ ⟨(-16871/20000), (-879/25000)⟩ (13713/100000) (9383/10000) (4077/10000) (69939/100000) (13713/100000) (761/10000) (139693/96000),
      ⟨(281898649/10000000), (235700821653428422813233701/304538585470000000000000000), (46371875/236001297), (46803754519832673815824886492039519986102020059463/2422197246896309507123393042201375000000000000000), (66061967016785794935385756097815130524940057084109/1897167389370050205764568177594125000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(53/210), (71/280)⟩, ⟨(19521102991018732441/48805000000000000000), (441568529/1000000000)⟩, (14836771/10000000), (148807/100000), (163677/50000)⟩,
   ⟨(13477043379/30453858547), (27336883203/17662741160), (183647/5000000)⟩, (281898649/10000000), (148911/100000), (326169/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip212Hull9
#print axioms Sharp.UniformTail.Strip212Hull9.hull_noisy
