module

public import UniformTail.Multi275.Strip275Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip275Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip275Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(55/168), (23/70)⟩ ⟨(861/20000), (54679/50000)⟩ (4753/50000) (4747/5000) (33893/100000) (28297/50000) (4753/50000) (7417/100000) (416380709741/350000000000),
      ⟨(3681193/250000), (70330889856150515113233701/328785644460000000000000000), (432400/1916537), (108825728250811816813210464559109720163/4301031325950501851800000000000000000), (1063414899517350781083311623275263978477/32790221513296317343000000000000000000)⟩⟩,
    slabs := [⟨⟨(861/20000), (54679/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(55/168), (23/70)⟩, ⟨(1071859244714668009/3050312500000000000), (1952368467/4000000000)⟩, (193747/250000), (17523/12500), (130517/50000)⟩,
   ⟨(11665271/20000000), (65347463/50000000), (887/40000)⟩, (3681193/250000), (70139/50000), (260503/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip275Hull2
#print axioms Sharp.UniformTail.Strip275Hull2.hull_noisy
