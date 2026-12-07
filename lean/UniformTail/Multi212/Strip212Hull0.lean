module

public import UniformTail.Multi212.Strip212Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip212Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip212Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(53/210), (71/280)⟩ ⟨(-20649/12500), (-42177/50000)⟩ (2101/25000) (19243/20000) (3943/10000) (13519/20000) (2101/25000) (4697/100000) (27463322378568265955069689984413407603406440999986739/19382677292189579707998561169726704397872800000000000),
      ⟨(47099689/2000000), (235700821653428422813233701/304538585470000000000000000), (927437500/4788111783), (218055191652535872928432001335350653013649/10696217145518956021218500000000000000000), (475693802802666274231635852116579102933/13041706950975002074250000000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(53/210), (71/280)⟩, ⟨(711859244714668009/1952200000000000000), (1188112279/2500000000)⟩, (2478931/2000000), (146919/100000), (323769/100000)⟩,
   ⟨(48822681/100000000), (40247283/25000000), (2283433/100000000)⟩, (47099689/2000000), (29387/20000), (323187/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip212Hull0
#print axioms Sharp.UniformTail.Strip212Hull0.hull_noisy
