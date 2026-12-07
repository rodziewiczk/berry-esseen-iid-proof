module

public import UniformTail.Multi235.Strip235Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip235Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip235Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(47/168), (59/210)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (697/6250) (94597/100000) (9113/25000) (62537/100000) (697/6250) (7129/100000) (2248653033373405247112081347070568452529623954046637185243/1704701667272685684678286794500429356512801033515625000000),
      ⟨(108664059/5000000), (1476711628846942680019103309/2831624975340000000000000000), (222725000/1071373779), (2424464593454486307098007885511721751484872581/109988179801534660000771167710400000000000000), (44338684943819709504476739647305008114941234387963/1285850634343085483695113977151000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(47/168), (59/210)⟩, ⟨(208638687300923246667/531884000000000000000), (9595314011/20000000000)⟩, (5719161/5000000), (7059/5000), (295361/100000)⟩,
   ⟨(2343247799/4528877805), (145841003/100000000), (70581/2500000)⟩, (108664059/5000000), (28261/20000), (147431/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip235Hull1
#print axioms Sharp.UniformTail.Strip235Hull1.hull_noisy
