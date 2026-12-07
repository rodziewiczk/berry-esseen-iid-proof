module

public import UniformTail.Multi239.Strip239Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip239Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip239Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(239/840), (2/7)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (12741/100000) (93867/100000) (39101/100000) (64727/100000) (12741/100000) (8261/100000) (69706593382283338544226948238448651354194111516158220272061/53478960825555888090937889932973673383311132217082000000000),
      ⟨(11150511/500000), (152943601110309319513233701/316227766050000000000000000), (1000000000/4744116741), (2971053379197549338385438329609648521295062900949/136964924699268095877451997331937500000000000000), (5619977668964720082940641843836552745417952251/167973001716999408474203354500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(239/840), (2/7)⟩, ⟨(28490902766075948728841/72710400000000000000000), (9521936877/20000000000)⟩, (586869/500000), (147161/100000), (148363/50000)⟩,
   ⟨(314088499/609651129), (17775681/12500000), (3181291/100000000)⟩, (11150511/500000), (147137/100000), (296559/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip239Hull3
#print axioms Sharp.UniformTail.Strip239Hull3.hull_noisy
