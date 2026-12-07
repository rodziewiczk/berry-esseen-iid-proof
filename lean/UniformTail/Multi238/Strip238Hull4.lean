module

public import UniformTail.Multi238.Strip238Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip238Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip238Hull4.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(17/60), (239/840)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (1669/12500) (93547/100000) (36689/100000) (1309/2000) (1669/12500) (8609/100000) (42083/32000),
      ⟨(28725891/1250000), (1401217092688823576719103309/2842480211130000000000000000), (2244359375/10657125738), (105762974276104421256694750338032377873381744021/4924981570304123459135721302250000000000000000), (112675251571754191590584049048417532768748959487/3383038300419266092671640613460000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(17/60), (239/840)⟩, ⟨(7570696161468772625729/18177600000000000000000), (182224777/400000000)⟩, (1511889/1250000), (17711/12500), (299379/100000)⟩,
   ⟨(5967587/12500000), (52384276531/36444955400), (417091/12500000)⟩, (28725891/1250000), (141689/100000), (9329/3125)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip238Hull4
#print axioms Sharp.UniformTail.Strip238Hull4.hull_noisy
