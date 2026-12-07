module

public import UniformTail.Multi269.Strip269Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip269Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip269Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(269/840), (9/28)⟩ ⟨(-149113/100000), (-7639/10000)⟩ (4511/50000) (47633/50000) (34003/100000) (57481/100000) (4511/50000) (6853/100000) (338005847899/280000000000),
      ⟨(2324593/156250), (7445351055925180228475791/29719765530000000000000000), (534375000/2397800447), (12725089014553453656854587451912869578283/509143118684827545452625000000000000000), (99564244872352337216862988520571767489/3025782771354578644500000000000000000)⟩⟩,
    slabs := [⟨⟨(-149113/100000), (-7639/10000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(269/840), (9/28)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (122347/156250), (34977/25000), (265913/100000)⟩,
   ⟨(14466183/25000000), (66851673/50000000), (1065297/50000000)⟩, (2324593/156250), (69931/50000), (265501/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip269Hull0
#print axioms Sharp.UniformTail.Strip269Hull0.hull_noisy
