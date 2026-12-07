module

public import UniformTail.Multi232.Strip232Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip232Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip232Hull2.txt"
private theorem count : cells.length = 13 := by decide +kernel
private def lookup (i : Fin 13) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 13) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 13 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(29/105), (233/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (6731/50000) (749/800) (2547/6250) (33299/50000) (6731/50000) (8519/100000) (12961/9600),
      ⟨(243325381/10000000), (1554186897110061783319103309/2820548484180000000000000000), (8839437500/42594452901), (193655404376677631907959999316710276852627693129/9061049250789929174059095657000000000000000000), (3757685490685162188671146767760664571747295627021889/111269523380136409178999735757123000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1067/2500)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩]⟩,
      ⟨⟨(-1067/2500), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(29/105), (233/840)⟩, ⟨(69820598821888108729/195220000000000000000), (4793612291/10000000000)⟩, (12806599/10000000), (75057/50000), (76469/25000)⟩,
   ⟨(5839976775/11038291216), (3615369/2500000), (3413939/100000000)⟩, (243325381/10000000), (150083/100000), (304817/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip232Hull2
#print axioms Sharp.UniformTail.Strip232Hull2.hull_noisy
