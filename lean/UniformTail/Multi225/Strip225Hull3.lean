module

public import UniformTail.Multi225.Strip225Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip225Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip225Hull3.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(15/56), (113/420)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (2663/20000) (93733/100000) (37667/100000) (66913/100000) (2663/20000) (161/2000) (526911950971911908105576743714108608736590769894444577080710299191589/388995425708632895308715063025129661389354743409804362119162500000000),
      ⟨(126740431/5000000), (1742665370132339691019103309/2793828019500000000000000000), (4336375000/21291306687), (10373211352230210541565735014003457637049459824261449656511/502453351244205725818144141191697955229000000000000000000), (15401873400559368907258141310513147114819653714594043446021/451012502374186238807500876060417465797000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(15/56), (113/420)⟩, ⟨(791596175977611589143/1926800000000000000000), (179445299/400000000)⟩, (6670549/5000000), (28543/20000), (155571/50000)⟩,
   ⟨(4148495789/8805754933), (106634615323/71778119600), (1720393/50000000)⟩, (126740431/5000000), (28563/20000), (155117/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip225Hull3
#print axioms Sharp.UniformTail.Strip225Hull3.hull_noisy
