module

public import UniformTail.Multi267.Strip267Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip267Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip267Hull1.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(89/280), (67/210)⟩ ⟨(-76391/100000), (271/10000)⟩ (13357/100000) (5821/6250) (37241/100000) (1893/3125) (13357/100000) (9871/100000) (84924880763/70000000000),
      ⟨(187965081/10000000), (773554320573672244819103309/2936477481840000000000000000), (4790500000/21358887291), (1700171634731158692157742677089281571323939/73414142017233749798052000000000000000000), (52929049727245996771927916844644567771897/1689012027345928910469600000000000000000)⟩⟩,
    slabs := [⟨⟨(-76391/100000), (271/10000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(89/280), (67/210)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (9892899/10000000), (3643/2500), (136279/50000)⟩,
   ⟨(2107031/4000000), (32319461/25000000), (1567149/50000000)⟩, (187965081/10000000), (145751/100000), (135847/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip267Hull1
#print axioms Sharp.UniformTail.Strip267Hull1.hull_noisy
