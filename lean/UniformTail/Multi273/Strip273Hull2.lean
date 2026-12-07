module

public import UniformTail.Multi273.Strip273Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip273Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip273Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(13/40), (137/420)⟩ ⟨(861/20000), (22033/20000)⟩ (9603/100000) (23729/25000) (17029/50000) (11403/20000) (9603/100000) (7423/100000) (836771862819/700000000000),
      ⟨(75053249/5000000), (666801598602434038219103309/2953552945770000000000000000), (1938550000/8621751537), (6643766588681531271174957433051274953091/264647194963862824425375000000000000000), (1324058063312687052852019885715641548468863/40770943849323989242504500000000000000000)⟩⟩,
    slabs := [⟨⟨(861/20000), (22033/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(13/40), (137/420)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (3950171/5000000), (140287/100000), (65753/25000)⟩,
   ⟨(57873069/100000000), (16421153/12500000), (449543/20000000)⟩, (75053249/5000000), (28073/20000), (262339/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip273Hull2
#print axioms Sharp.UniformTail.Strip273Hull2.hull_noisy
