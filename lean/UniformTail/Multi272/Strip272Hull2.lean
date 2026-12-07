module

public import UniformTail.Multi272.Strip272Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip272Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip272Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(34/105), (13/40)⟩ ⟨(819/20000), (27633/25000)⟩ (1929/20000) (47453/50000) (8523/25000) (2859/5000) (1929/20000) (7417/100000) (239658470183/200000000000),
      ⟨(15152329/1000000), (10857833580451964116176243/46837484990000000000000000), (7312500/32579461), (415193983913540191485824289058706711899/16599903207681518111500000000000000000), (105306957907701378586943913382228223419/3237615368240137254500000000000000000)⟩⟩,
    slabs := [⟨⟨(819/20000), (27633/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(34/105), (13/40)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (797491/1000000), (28059/20000), (26371/10000)⟩,
   ⟨(5765149/10000000), (5268567/4000000), (2261617/100000000)⟩, (15152329/1000000), (140307/100000), (263169/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip272Hull2
#print axioms Sharp.UniformTail.Strip272Hull2.hull_noisy
