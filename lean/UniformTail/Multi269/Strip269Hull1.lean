module

public import UniformTail.Multi269.Strip269Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip269Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip269Hull1.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(269/840), (9/28)⟩ ⟨(-76391/100000), (271/10000)⟩ (411/3125) (93203/100000) (36937/100000) (15041/25000) (411/3125) (2457/25000) (338005847899/280000000000),
      ⟨(184223981/10000000), (7445351055925180228475791/29719765530000000000000000), (1068750000/4749281243), (1028915222743071827834603926860437795269/44012155170184174305150000000000000000), (14147772793055464624682354072925046667/452244277470012504750000000000000000)⟩⟩,
    slabs := [⟨⟨(-76391/100000), (271/10000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(269/840), (9/28)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (9695999/10000000), (145379/100000), (270867/100000)⟩,
   ⟨(53232177/100000000), (128703649/100000000), (3075893/100000000)⟩, (184223981/10000000), (145371/100000), (26987/10000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip269Hull1
#print axioms Sharp.UniformTail.Strip269Hull1.hull_noisy
