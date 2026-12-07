module

public import UniformTail.Multi265.Strip265Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip265Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip265Hull1.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(53/168), (19/60)⟩ ⟨(-77303/100000), (1051/50000)⟩ (6789/50000) (46531/50000) (18779/50000) (30541/50000) (6789/50000) (397/4000) (121937070917/100000000000),
      ⟨(191866997/10000000), (115842744570107378145586187/418658572170000000000000000), (194750000/871228377), (7300564387640031676221596282112157448059/318345891816319519240500000000000000000), (6755140241613533828340527421092945897899/215304427746955250956500000000000000000)⟩⟩,
    slabs := [⟨⟨(-77303/100000), (1051/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(53/168), (19/60)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (10098263/10000000), (146139/100000), (68613/25000)⟩,
   ⟨(6513203/12500000), (25968563/20000000), (3196847/100000000)⟩, (191866997/10000000), (146163/100000), (273723/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip265Hull1
#print axioms Sharp.UniformTail.Strip265Hull1.hull_noisy
