module

public import UniformTail.Multi231.Strip231Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip231Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip231Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(11/40), (29/105)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (1571/12500) (47037/50000) (1997/5000) (32721/50000) (1571/12500) (7789/100000) (80559553740098230830992530105065728600356763761159888949099/60442915678778277541112143203979147939150459100600000000000),
      ⟨(117582317/5000000), (1580452149221101484419103309/2816806703130000000000000000), (1763200000/8537520537), (302214578393891387705560716019895739695752295503/14304835182615735025103569043625000000000000000), (5625564048194580919929528986057036778681483052991/165022692029350330816866639715875000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(11/40), (29/105)⟩, ⟨(86075734316437531965363/223508800000000000000000), (9487800821/20000000000)⟩, (6188543/5000000), (14829/10000), (303797/100000)⟩,
   ⟨(2282896748/4528877805), (146216403/100000000), (640543/20000000)⟩, (117582317/5000000), (74199/50000), (151637/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip231Hull3
#print axioms Sharp.UniformTail.Strip231Hull3.hull_noisy
