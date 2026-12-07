module

public import UniformTail.Multi239.Strip239Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip239Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip239Hull5.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(239/840), (2/7)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (6769/50000) (11687/12500) (3993/10000) (65451/100000) (6769/50000) (8803/100000) (132971/96000),
      ⟨(28748349/1250000), (152943601110309319513233701/316227766050000000000000000), (1000000000/4734702861), (19733514370955762271714455209408792351321/915914018056587002738250000000000000000), (250771669337544573534861985376225734813/7568643399233381083500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(239/840), (2/7)⟩, ⟨(69820598821888108729/195220000000000000000), (4793612291/10000000000)⟩, (1513071/1250000), (29747/20000), (299029/100000)⟩,
   ⟨(1809938833/3513641845), (141255409/100000000), (3373411/100000000)⟩, (28748349/1250000), (74397/50000), (3723/1250)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip239Hull5
#print axioms Sharp.UniformTail.Strip239Hull5.hull_noisy
