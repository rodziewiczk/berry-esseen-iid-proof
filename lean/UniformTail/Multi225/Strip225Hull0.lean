module

public import UniformTail.Multi225.Strip225Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip225Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip225Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(15/56), (113/420)⟩ ⟨(-32967/20000), (-41699/50000)⟩ (4767/50000) (23891/25000) (4817/12500) (65951/100000) (4767/50000) (5733/100000) (503589975856414806080101524405716259003975115159/370530085461808858839934361767519637471250000000),
      ⟨(218473609/10000000), (1742665370132339691019103309/2793828019500000000000000000), (8672750000/43002870057), (2766625170761609186360920122525273972439/130826805711956767606200000000000000000), (109232878339573389922658883503368982902063/3106084128099023588307000000000000000000)⟩⟩,
    slabs := [⟨⟨(-32967/20000), (-41699/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(15/56), (113/420)⟩, ⟨(711859244714668009/1952200000000000000), (9560506209/20000000000)⟩, (11498611/10000000), (36347/25000), (38793/12500)⟩,
   ⟨(12459269/25000000), (38218189/25000000), (2487823/100000000)⟩, (218473609/10000000), (145453/100000), (15481/5000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip225Hull0
#print axioms Sharp.UniformTail.Strip225Hull0.hull_noisy
