module

public import UniformTail.Multi226.Strip226Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip226Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip226Hull4.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(113/420), (227/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (3313/25000) (23459/25000) (41277/100000) (67189/100000) (3313/25000) (401/5000) (11361/8000),
      ⟨(125448469/5000000), (1715079629951299989919103309/2797721171280000000000000000), (4348468750/21296821833), (12182009382099510825642055965423961243645219162069343/588155377452478887558270684481596000000000000000000), (48546193508941985747883993671271858316161099691032629/1418394866318182479402092416729716000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(113/420), (227/840)⟩, ⟨(711859244714668009/1952200000000000000), (4767213923/10000000000)⟩, (6602551/5000000), (75457/50000), (31037/10000)⟩,
   ⟨(9045438971/18002740702), (147840823/100000000), (1707887/50000000)⟩, (125448469/5000000), (150887/100000), (310189/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip226Hull4
#print axioms Sharp.UniformTail.Strip226Hull4.hull_noisy
