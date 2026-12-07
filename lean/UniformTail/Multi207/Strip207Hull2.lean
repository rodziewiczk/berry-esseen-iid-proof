module

public import UniformTail.Multi207.Strip207Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip207Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip207Hull2.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(69/280), (26/105)⟩ ⟨(-16871/20000), (-879/25000)⟩ (439/4000) (11891/12500) (5201/12500) (13383/20000) (439/4000) (184/3125) (8862514638892659439878914973333819666074714766428344072480409/6171269909810368408027726855932001921723384719815217187500000),
      ⟨(33883897/1250000), (2276842603386054310819103309/2719264607010000000000000000), (256750000/1336683789), (1316537580759545260379248395932160409967655406893913/67169888742483466190873184110761500000000000000000), (48871646158608170656170112161259375442716814993/1337672694383966605360697061060000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(69/280), (26/105)⟩, ⟨(72694968610474829089/195220000000000000000), (9295919081/20000000000)⟩, (1783363/1250000), (151151/100000), (64987/20000)⟩,
   ⟨(2104674825/4444136143), (80268803/50000000), (93971/3125000)⟩, (33883897/1250000), (37791/25000), (6487/2000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip207Hull2
#print axioms Sharp.UniformTail.Strip207Hull2.hull_noisy
