module

public import UniformTail.Multi220.Strip220Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip220Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip220Hull1.txt"
private theorem count : cells.length = 2 := by decide +kernel
private def lookup (i : Fin 2) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 2) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 2 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(11/42), (221/840)⟩ ⟨(-83667/100000), (-107/5000)⟩ (9593/100000) (95451/100000) (35167/100000) (3857/6250) (9593/100000) (2841/50000) (37053101616402992029152355416067542995850065011486010077841079/26841559394528498719323051533341440259498617954578450000000000),
      ⟨(9333883/400000), (1883895291212538196519103309/2773976162580000000000000000), (8549937500/42980746851), (243840342201430485562374207963372993801743/11272345986111680093421000000000000000000), (206784912500742460480532246195167006846153/5662011076363992520879800000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(11/42), (221/840)⟩, ⟨(28490902766075948728841/72710400000000000000000), (596849923/1250000000)⟩, (491257/400000), (68729/50000), (303759/100000)⟩,
   ⟨(1131295411/2201568383), (38751953/25000000), (2537989/100000000)⟩, (9333883/400000), (137569/100000), (60717/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip220Hull1
#print axioms Sharp.UniformTail.Strip220Hull1.hull_noisy
