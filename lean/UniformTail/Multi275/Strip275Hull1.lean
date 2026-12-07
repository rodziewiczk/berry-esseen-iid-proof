module

public import UniformTail.Multi275.Strip275Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip275Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip275Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(55/168), (23/70)⟩ ⟨(-73997/100000), (2153/50000)⟩ (2499/20000) (11679/12500) (36083/100000) (58681/100000) (2499/20000) (963/10000) (416380709741/350000000000),
      ⟨(86495961/5000000), (70330889856150515113233701/328785644460000000000000000), (1081000000/4758163179), (14084073708330680037074280276451832533139/585267843430370070061000000000000000000), (2120574834369044515049498862602910825491/67911690082046202847000000000000000000)⟩⟩,
    slabs := [⟨⟨(-73997/100000), (2153/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(55/168), (23/70)⟩, ⟨(1071859244714668009/3050312500000000000), (1952368467/4000000000)⟩, (4552419/5000000), (144363/100000), (132399/50000)⟩,
   ⟨(10991239/20000000), (127073759/100000000), (2894629/100000000)⟩, (86495961/5000000), (144387/100000), (263979/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip275Hull1
#print axioms Sharp.UniformTail.Strip275Hull1.hull_noisy
