module

public import UniformTail.Multi248.Strip248Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip248Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip248Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(31/105), (83/280)⟩ ⟨(-189/100000), (120339/100000)⟩ (5319/50000) (94739/100000) (36607/100000) (31021/50000) (5319/50000) (1809/25000) (13494788058229486492776387534377311817313902845844371/10597365431543636062135663441508179062536600000000000),
      ⟨(189665353/10000000), (129319325139269618413233701/319677571990000000000000000), (51096875/238594867), (52986828085227570389811623494095690463283/2333226089871843391445500000000000000000), (99797399921515996904787506076683188910149/2988807950348120868007250000000000000000)⟩⟩,
    slabs := [⟨⟨(-189/100000), (120339/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(31/105), (83/280)⟩, ⟨(69820598821888108729/195220000000000000000), (9666763839/20000000000)⟩, (9982387/10000000), (142777/100000), (287207/100000)⟩,
   ⟨(26245587/50000000), (140653181/100000000), (130717/5000000)⟩, (189665353/10000000), (1429/1000), (286099/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip248Hull3
#print axioms Sharp.UniformTail.Strip248Hull3.hull_noisy
