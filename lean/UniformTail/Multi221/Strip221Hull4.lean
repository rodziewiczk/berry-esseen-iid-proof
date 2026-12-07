module

public import UniformTail.Multi221.Strip221Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip221Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip221Hull4.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(221/840), (37/140)⟩ ⟨(-83667/100000), (-107/5000)⟩ (384/3125) (94199/100000) (2227/6250) (32989/50000) (384/3125) (7341/100000) (132971/96000),
      ⟨(254510111/10000000), (206134349367388721713233701/308666486730000000000000000), (476375000/2371132393), (10318612023636791146358048839151517089313119092756641968438939/494510374080675684079065113939219806571130500000000000000000), (643891469120092014311581563298871992856714871857709395091301/18433580359662538348895496699803085596203500000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(221/840), (37/140)⟩, ⟨(1239025825575897012889/2908416000000000000000), (4444136143/10000000000)⟩, (13395269/10000000), (69073/50000), (312619/100000)⟩,
   ⟨(4167023699/8805754933), (216308285353/142212356576), (1609543/50000000)⟩, (254510111/10000000), (8637/6250), (311337/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip221Hull4
#print axioms Sharp.UniformTail.Strip221Hull4.hull_noisy
