module

public import UniformTail.Multi275.Strip275Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip275Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip275Hull0.txt"
private theorem count : cells.length = 2 := by decide +kernel
private def lookup (i : Fin 2) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 2) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 2 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(55/168), (23/70)⟩ ⟨(-146849/100000), (-18499/25000)⟩ (9029/100000) (23799/25000) (16897/50000) (14103/25000) (9029/100000) (7053/100000) (416380709741/350000000000),
      ⟨(1782523/125000), (70330889856150515113233701/328785644460000000000000000), (1081000000/4796686293), (112029180381682173522147725844282787336213/4401717256694925203309000000000000000000), (29662815597277258016752630674478850413/910452816448914739000000000000000000)⟩⟩,
    slabs := [⟨⟨(-146849/100000), (-18499/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(55/168), (23/70)⟩, ⟨(1071859244714668009/3050312500000000000), (1952368467/4000000000)⟩, (93817/125000), (8757/6250), (130531/50000)⟩,
   ⟨(11779723/20000000), (131307531/100000000), (2108443/100000000)⟩, (1782523/125000), (35037/25000), (52053/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip275Hull0
#print axioms Sharp.UniformTail.Strip275Hull0.hull_noisy
