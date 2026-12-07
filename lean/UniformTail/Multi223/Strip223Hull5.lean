module

public import UniformTail.Multi223.Strip223Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip223Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip223Hull5.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(223/840), (4/15)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (13643/100000) (46837/50000) (39273/100000) (68201/100000) (13643/100000) (8147/100000) (11361/8000),
      ⟨(260753473/10000000), (256928156361345584745586187/397994974920000000000000000), (35200000/173624931), (1708297710915459341615657019978283929305851/83242046521492600000602000000000000000000), (486386787050182182186313491631237031123/14152409682643927035600000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(223/840), (4/15)⟩, ⟨(241729493761131127087/588426451856000000000), (8968611613/20000000000)⟩, (13723867/10000000), (36553/25000), (63053/20000)⟩,
   ⟨(3715128888/7738791179), (106498818469/70754662208), (708341/20000000)⟩, (260753473/10000000), (73091/50000), (9823/3125)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip223Hull5
#print axioms Sharp.UniformTail.Strip223Hull5.hull_noisy
