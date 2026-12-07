module

public import UniformTail.Multi227.Strip227Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip227Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip227Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(227/840), (19/70)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (10063/100000) (95223/100000) (36987/100000) (3147/5000) (10063/100000) (3081/50000) (21301185770571971677186203449277737718352330026104028493539/15765586732678405381305535709538976835561413272513437500000),
      ⟨(22231121/1000000), (62507924856120751437744567/103762549450000000000000000), (969000000/4772201483), (170171774249903167033857030916308639868609/7818794312058769375864500000000000000000), (4894040591384628347805653337016630444241/137683859768305282612250000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(227/840), (19/70)⟩, ⟨(279891758397321890321/727104000000000000000), (2389220807/5000000000)⟩, (1170059/1000000), (35501/25000), (3767/1250)⟩,
   ⟨(4652107751/8893932810), (151070473/100000000), (2608133/100000000)⟩, (22231121/1000000), (142051/100000), (3767/1250)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip227Hull1
#print axioms Sharp.UniformTail.Strip227Hull1.hull_noisy
