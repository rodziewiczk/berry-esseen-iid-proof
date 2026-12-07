module

public import UniformTail.Multi243.Strip243Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip243Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip243Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(81/280), (61/210)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (3157/25000) (46927/50000) (38557/100000) (63903/100000) (3157/25000) (8377/100000) (500362325223440662709272527627218104905659131963876916837323/387972320978241432799547911908825221442030057976012500000000),
      ⟨(107953687/5000000), (1279794492658625071219103309/2860087411440000000000000000), (9089000000/42722289981), (383182539237769316345232505588963181671140798001/17377063807099447826951831276000000000000000000), (21733278679074626964074796568377726765444642433/653803669954353219938119308000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(81/280), (61/210)⟩, ⟨(28490902766075948728841/72710400000000000000000), (2389220807/5000000000)⟩, (5681773/5000000), (73179/50000), (9152/3125)⟩,
   ⟨(9298235/17756829), (7024419/5000000), (3124059/100000000)⟩, (107953687/5000000), (146311/100000), (292373/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip243Hull3
#print axioms Sharp.UniformTail.Strip243Hull3.hull_noisy
