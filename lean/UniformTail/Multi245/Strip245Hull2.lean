module

public import UniformTail.Multi245.Strip245Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip245Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip245Hull2.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(7/24), (41/140)⟩ ⟨(-40449/50000), (-147/50000)⟩ (6553/50000) (93579/100000) (4869/12500) (12833/20000) (6553/50000) (8887/100000) (42083/32000),
      ⟨(21886993/1000000), (136974002451282852113233701/318551408770000000000000000), (1014750000/4742054429), (115104295130828258392684688455299806016434109816411/5139154651693797107399246507027125000000000000000), (1361780691732515731302728656710660627272084409830301/41228207393491509593592377821893500000000000000000)⟩⟩,
    slabs := [⟨⟨(-40449/50000), (-147/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(7/24), (41/140)⟩, ⟨(69820598821888108729/195220000000000000000), (9614598189/20000000000)⟩, (1151947/1000000), (29423/20000), (146277/50000)⟩,
   ⟨(79102504439/144627851248), (17371361/12500000), (3223379/100000000)⟩, (21886993/1000000), (73627/50000), (291573/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip245Hull2
#print axioms Sharp.UniformTail.Strip245Hull2.hull_noisy
