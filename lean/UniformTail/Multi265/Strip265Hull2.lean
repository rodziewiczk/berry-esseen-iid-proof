module

public import UniformTail.Multi265.Strip265Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip265Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip265Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(53/168), (19/60)⟩ ⟨(2101/100000), (28333/25000)⟩ (9961/100000) (94837/100000) (17361/50000) (58651/100000) (9961/100000) (7403/100000) (121937070917/100000000000),
      ⟨(161912813/10000000), (115842744570107378145586187/418658572170000000000000000), (194750000/878711733), (7193654186960061998056807442101512423599/295680301947898469944500000000000000000), (3883963154990460038733448492683248884123/118648173784423092265500000000000000000)⟩⟩,
    slabs := [⟨⟨(2101/100000), (28333/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(53/168), (19/60)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (8521727/10000000), (17597/12500), (270443/100000)⟩,
   ⟨(56101903/100000000), (1677153/1250000), (2365363/100000000)⟩, (161912813/10000000), (70383/50000), (269733/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip265Hull2
#print axioms Sharp.UniformTail.Strip265Hull2.hull_noisy
