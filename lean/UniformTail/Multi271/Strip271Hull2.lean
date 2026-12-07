module

public import UniformTail.Multi271.Strip271Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip271Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip271Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(271/840), (34/105)⟩ ⟨(677/20000), (110917/100000)⟩ (969/10000) (18979/20000) (34197/100000) (2871/5000) (969/10000) (3707/50000) (630641966177/525000000000),
      ⟨(152960963/10000000), (701505513879513440419103309/2947948439310000000000000000), (9656000000/43096267683), (1255792128913845808885471096712672182136411/50401349364020835781778625000000000000000), (82759924418121679385406262490016357452297/2541540639487994733668625000000000000000)⟩⟩,
    slabs := [⟨⟨(677/20000), (110917/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(271/840), (34/105)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (8050577/10000000), (140337/100000), (264567/100000)⟩,
   ⟨(14357339/25000000), (33014981/25000000), (2276037/100000000)⟩, (152960963/10000000), (70201/50000), (264159/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip271Hull2
#print axioms Sharp.UniformTail.Strip271Hull2.hull_noisy
