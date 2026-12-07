module

public import UniformTail.Multi268.Strip268Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip268Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip268Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(67/210), (269/840)⟩ ⟨(-29959/20000), (-7639/10000)⟩ (73/800) (47613/50000) (8549/25000) (57731/100000) (73/800) (69/1000) (242034917953/200000000000),
      ⟨(18851401/1250000), (755211996882632543719103309/2939378123430000000000000000), (9599937500/43148141631), (630160551430904598916427379205746538051613/25337339726457842131298250000000000000000), (27784354712591009307588270020987071457969/844811454065114107393500000000000000000)⟩⟩,
    slabs := [⟨⟨(-29959/20000), (-7639/10000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(67/210), (269/840)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (992179/1250000), (70021/50000), (133599/50000)⟩,
   ⟨(11515267/20000000), (133982883/100000000), (2158409/100000000)⟩, (18851401/1250000), (140137/100000), (33313/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip268Hull0
#print axioms Sharp.UniformTail.Strip268Hull0.hull_noisy
