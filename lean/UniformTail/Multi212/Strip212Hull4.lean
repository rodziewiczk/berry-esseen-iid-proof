module

public import UniformTail.Multi212.Strip212Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip212Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip212Hull4.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(53/210), (71/280)⟩ ⟨(-16871/20000), (-879/25000)⟩ (2703/25000) (47499/50000) (35827/100000) (63801/100000) (2703/25000) (6059/100000) (1966975415117138417880703776856480823699413250866966033932683387/1392039132152687463188711130979167775774732650641682400000000000),
      ⟨(65074981/2500000), (235700821653428422813233701/304538585470000000000000000), (927437500/4756986199), (1740048915190859328985888913723959719718415813302103/85205666767946024994533766924625250000000000000000), (571855422421250818580266153081012546196997864921/15691490755803062517161605648300000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(53/210), (71/280)⟩, ⟨(15571753148494315465063/36840332501913600000000), (4444136143/10000000000)⟩, (3424999/2500000), (69099/50000), (19631/6250)⟩,
   ⟨(4129865152/8805754933), (31540909/20000000), (2918649/100000000)⟩, (65074981/2500000), (17287/12500), (313543/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip212Hull4
#print axioms Sharp.UniformTail.Strip212Hull4.hull_noisy
