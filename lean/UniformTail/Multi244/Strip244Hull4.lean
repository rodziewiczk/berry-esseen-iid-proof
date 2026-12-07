module

public import UniformTail.Multi244.Strip244Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip244Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip244Hull4.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(61/210), (7/24)⟩ ⟨(-40833/50000), (-403/50000)⟩ (6537/50000) (93583/100000) (36077/100000) (6419/10000) (6537/50000) (1743/20000) (87615379474910131199370867143593444181612615837511563251/68184128804575815691385198871665999254177846452000000000),
      ⟨(109152283/5000000), (179452888098226481445586187/409076704350000000000000000), (26562500/124427421), (5682010733714651307615433239305499937848153871/257834026753727826845876703300000000000000000), (64163885940262319105688477189576199849498336177/1940802111770523598595328000750000000000000000)⟩⟩,
    slabs := [⟨⟨(-40833/50000), (-403/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(61/210), (7/24)⟩, ⟨(29637707169147399464249/72710400000000000000000), (1147195673/2500000000)⟩, (5744857/5000000), (141003/100000), (36673/12500)⟩,
   ⟨(12259851/25000000), (207168585607/146316270960), (3223117/100000000)⟩, (109152283/5000000), (140951/100000), (292233/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip244Hull4
#print axioms Sharp.UniformTail.Strip244Hull4.hull_noisy
