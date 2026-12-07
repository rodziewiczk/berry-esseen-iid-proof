module

public import UniformTail.Multi226.Strip226Hull7Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip226Hull7
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip226Hull7.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(113/420), (227/840)⟩ ⟨(-981/50000), (26169/20000)⟩ (5823/50000) (18921/20000) (20057/50000) (167/250) (5823/50000) (1743/25000) (115212431495050695667486581123269182174697066900553/85189337827354802023703689367978773173659375000000),
      ⟨(234350503/10000000), (1715079629951299989919103309/2797721171280000000000000000), (4348468750/21385334943), (27260588587780802547141380868800791877971/1324525007708722144332000000000000000000), (110819431453560377691695985190490233758451/3223509729316375981356000000000000000000)⟩⟩,
    slabs := [⟨⟨(-981/50000), (26169/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(113/420), (227/840)⟩, ⟨(711859244714668009/1952200000000000000), (9560506209/20000000000)⟩, (12334237/10000000), (74287/50000), (311061/100000)⟩,
   ⟨(47767681/100000000), (149854101/100000000), (1507177/50000000)⟩, (234350503/10000000), (74311/50000), (309971/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip226Hull7
#print axioms Sharp.UniformTail.Strip226Hull7.hull_noisy
