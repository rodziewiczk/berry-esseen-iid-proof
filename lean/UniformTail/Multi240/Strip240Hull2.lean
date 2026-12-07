module

public import UniformTail.Multi240.Strip240Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip240Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip240Hull2.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(2/7), (241/840)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (6613/50000) (93607/100000) (39541/100000) (2034/3125) (6613/50000) (8729/100000) (12961/9600),
      ⟨(113769359/5000000), (1351987808641744174519103309/2849595366240000000000000000), (9022437500/42648982551), (15886349995572419994524995952690777424277771811/722846180106612987632348904000000000000000000), (203752665962093735222187948146943024564980404047707/6118484633736801472841815924776000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(2/7), (241/840)⟩, ⟨(83402281756707328692867/228886400000000000000000), (9614598189/20000000000)⟩, (5987861/5000000), (148119/100000), (7439/2500)⟩,
   ⟨(77830918119/144627851248), (35280531/25000000), (3290289/100000000)⟩, (113769359/5000000), (148087/100000), (296549/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip240Hull2
#print axioms Sharp.UniformTail.Strip240Hull2.hull_noisy
