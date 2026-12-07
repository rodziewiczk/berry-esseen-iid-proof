module

public import UniformTail.Multi245.Strip245Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip245Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip245Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(7/24), (41/140)⟩ ⟨(-40449/50000), (-147/50000)⟩ (1261/10000) (23457/25000) (1199/3125) (63617/100000) (1261/10000) (2117/25000) (7353659115077629407851760295958116860170692821926903817803899/5731586153315386842591331145378534481473031235070350000000000),
      ⟨(212945331/10000000), (136974002451282852113233701/318551408770000000000000000), (8250000/38600387), (114631723066307736851826622907570689629460624701407/5152891795827662677504088168594500000000000000000), (685999009034735844963066145294209057488617537311771/20706296823683268106501619958077750000000000000000)⟩⟩,
    slabs := [⟨⟨(-40449/50000), (-147/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(7/24), (41/140)⟩, ⟨(28490902766075948728841/72710400000000000000000), (9614598189/20000000000)⟩, (11207649/10000000), (29209/20000), (291051/100000)⟩,
   ⟨(38894861261/73477028848), (139594103/100000000), (3105151/100000000)⟩, (212945331/10000000), (146081/100000), (58113/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip245Hull3
#print axioms Sharp.UniformTail.Strip245Hull3.hull_noisy
