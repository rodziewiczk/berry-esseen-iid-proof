module

public import UniformTail.Multi211.Strip211Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip211Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip211Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(211/840), (53/210)⟩ ⟨(-16871/20000), (-879/25000)⟩ (6017/50000) (47309/50000) (42573/100000) (13609/20000) (6017/50000) (663/10000) (3425801374485310825775079522938002336356204005353284434657396887/2419159780450055619357107305068159616012460793229202600000000000),
      ⟨(33883897/1250000), (2151974273891895506419103309/2736585464130000000000000000), (8321000000/42667771797), (12095798902250278096785536525340798080062303966146013/613496569245975720211958502160295250000000000000000), (211567766773366329411232238110995921938175358917079/5911795337113111204985999201509500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(211/840), (53/210)⟩, ⟨(72694968610474829089/195220000000000000000), (9421889037/20000000000)⟩, (1783363/1250000), (19151/12500), (161689/50000)⟩,
   ⟨(4256773881/8888272286), (157090157/100000000), (3247683/100000000)⟩, (33883897/1250000), (30657/20000), (161689/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip211Hull3
#print axioms Sharp.UniformTail.Strip211Hull3.hull_noisy
