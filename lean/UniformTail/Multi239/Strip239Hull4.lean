module

public import UniformTail.Multi239.Strip239Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip239Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip239Hull4.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(239/840), (2/7)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (13261/100000) (2924/3125) (363/1000) (4073/6250) (13261/100000) (1077/12500) (42083/32000),
      ⟨(227827081/10000000), (152943601110309319513233701/316227766050000000000000000), (1000000000/4737974297), (201172613862271454238856228255150587748579676461/9297870968168913870821641764750000000000000000), (22254722416848852427249481683691395139053997/668297248830331859301614625000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(239/840), (2/7)⟩, ⟨(7570696161468772625729/18177600000000000000000), (182224777/400000000)⟩, (11990899/10000000), (140941/100000), (298683/100000)⟩,
   ⟨(47991857/100000000), (52384276531/36444955400), (3306647/100000000)⟩, (227827081/10000000), (8809/6250), (297327/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip239Hull4
#print axioms Sharp.UniformTail.Strip239Hull4.hull_noisy
