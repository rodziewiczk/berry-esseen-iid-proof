module

public import UniformTail.Multi266.Strip266Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip266Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip266Hull1.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(19/60), (89/280)⟩ ⟨(-76391/100000), (271/10000)⟩ (337/2500) (93093/100000) (37387/100000) (15219/25000) (337/2500) (4957/50000) (1702789054383/1400000000000),
      ⟨(95003667/5000000), (88012969512190216213233701/325950533090000000000000000), (531218750/2372377189), (4675178586317345975522056975279115051933/202902385616218886279500000000000000000), (8183689730508177403813011060726820387471/261212760761248882659937500000000000000)⟩⟩,
    slabs := [⟨⟨(-76391/100000), (271/10000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(19/60), (89/280)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (5000193/5000000), (72969/50000), (136909/50000)⟩,
   ⟨(13094177/25000000), (129544483/100000000), (1584139/50000000)⟩, (95003667/5000000), (18241/12500), (272801/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip266Hull1
#print axioms Sharp.UniformTail.Strip266Hull1.hull_noisy
