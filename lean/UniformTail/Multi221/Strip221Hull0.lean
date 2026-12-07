module

public import UniformTail.Multi221.Strip221Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip221Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip221Hull0.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(221/840), (37/140)⟩ ⟨(-20649/12500), (-41833/50000)⟩ (9653/100000) (47781/50000) (7847/20000) (2673/4000) (9653/100000) (1417/25000) (1854865475131121153424684076055924174573815984709559/1348495889420497243056399098215660371995600000000000),
      ⟨(227357971/10000000), (206134349367388721713233701/308666486730000000000000000), (476375000/2387616189), (289926703228065813079994465127329806133551/13960586015009762371423250000000000000000), (7238532205524031020157398853043420131069/204662494310382899619500000000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-41833/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(221/840), (37/140)⟩, ⟨(711859244714668009/1952200000000000000), (2389220807/5000000000)⟩, (11966209/10000000), (146667/100000), (7881/2500)⟩,
   ⟨(9807427/20000000), (154759849/100000000), (1273139/50000000)⟩, (227357971/10000000), (146737/100000), (39289/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip221Hull0
#print axioms Sharp.UniformTail.Strip221Hull0.hull_noisy
