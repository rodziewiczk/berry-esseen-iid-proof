module

public import UniformTail.Multi232.Strip232Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip232Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip232Hull0.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(29/105), (233/840)⟩ ⟨(-32967/20000), (-41699/50000)⟩ (1021/10000) (9517/10000) (38293/100000) (65127/100000) (1021/10000) (797/12500) (377749661978942134175493822362071084451477129276933/283861698697539942642870984209564185151900000000000),
      ⟨(21136341/1000000), (1554186897110061783319103309/2820548484180000000000000000), (883943750/4294858869), (17928109546014730367821390634959609577/833760696873913195800000000000000000), (143710691608728889002428084702649544395367/4173149004974577511107000000000000000000)⟩⟩,
    slabs := [⟨⟨(-32967/20000), (-41699/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(29/105), (233/840)⟩, ⟨(69820598821888108729/195220000000000000000), (9595314011/20000000000)⟩, (1112439/1000000), (145207/100000), (9502/3125)⟩,
   ⟨(2514993/5000000), (74311649/50000000), (261091/10000000)⟩, (21136341/1000000), (29057/20000), (7571/2500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip232Hull0
#print axioms Sharp.UniformTail.Strip232Hull0.hull_noisy
