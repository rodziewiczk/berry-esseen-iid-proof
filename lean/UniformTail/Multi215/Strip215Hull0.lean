module

public import UniformTail.Multi215.Strip215Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip215Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip215Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/168), (9/35)⟩ ⟨(-20649/12500), (-42177/50000)⟩ (8767/100000) (96023/100000) (39327/100000) (67281/100000) (8767/100000) (4983/100000) (148003617583225480619728918838614750676742900059/105508395236620981962747409250526783887500000000),
      ⟨(232149961/10000000), (225625249546415189113233701/305941170850000000000000000), (936000000/4784433451), (278542329689878819308188820012155764663/13563024067474993058500000000000000000), (210980690510543434933203952093330988767/5839154289100211667437500000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/168), (9/35)⟩, ⟨(711859244714668009/1952200000000000000), (9521936877/20000000000)⟩, (12218419/10000000), (7331/5000), (160319/50000)⟩,
   ⟨(9790189/20000000), (9934139/6250000), (2358501/100000000)⟩, (232149961/10000000), (146781/100000), (64013/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip215Hull0
#print axioms Sharp.UniformTail.Strip215Hull0.hull_noisy
