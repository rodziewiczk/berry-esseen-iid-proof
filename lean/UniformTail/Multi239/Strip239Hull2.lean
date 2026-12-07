module

public import UniformTail.Multi239.Strip239Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip239Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip239Hull2.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(239/840), (2/7)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (13349/100000) (23391/25000) (3983/10000) (523/800) (13349/100000) (8773/100000) (12961/9600),
      ⟨(230366507/10000000), (152943601110309319513233701/316227766050000000000000000), (200000000/947385551), (1356877013674106450661330852619399108236962405947/61960211804550021610184682380221875000000000000), (142352961262701025199683821902288684110817890829/4272008446217941023356602774500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(239/840), (2/7)⟩, ⟨(83402281756707328692867/228886400000000000000000), (4793612291/10000000000)⟩, (12124553/10000000), (148563/100000), (149467/50000)⟩,
   ⟨(77830918119/144627851248), (141437043/100000000), (665601/20000000)⟩, (230366507/10000000), (148611/100000), (59549/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip239Hull2
#print axioms Sharp.UniformTail.Strip239Hull2.hull_noisy
