module

public import UniformTail.Multi213.Strip213Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip213Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip213Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(71/280), (107/420)⟩ ⟨(-20649/12500), (-42177/50000)⟩ (533/6250) (1923/2000) (39381/100000) (67437/100000) (533/6250) (1199/25000) (67117424218919395940597221550514233711670289217534057/47528958485681589038331416678798495384106300000000000),
      ⟨(23439407/1000000), (2090860597214816104219103309/2745081966060000000000000000), (8372750000/43081563861), (248961318881613273300756955511043167973047/12181629451051098462039000000000000000000), (109543525841500878615951054278577098694503/3014316559412267172365400000000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(71/280), (107/420)⟩, ⟨(711859244714668009/1952200000000000000), (9521936877/20000000000)⟩, (1233653/1000000), (29357/20000), (322983/100000)⟩,
   ⟨(24430911/50000000), (160300573/100000000), (2309379/100000000)⟩, (23439407/1000000), (4589/3125), (322017/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip213Hull0
#print axioms Sharp.UniformTail.Strip213Hull0.hull_noisy
