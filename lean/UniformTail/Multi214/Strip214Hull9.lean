module

public import UniformTail.Multi214.Strip214Hull9Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip214Hull9
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip214Hull9.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(107/420), (43/168)⟩ ⟨(-16871/20000), (-4009/6250)⟩ (691/6250) (18991/20000) (38333/100000) (847/1250) (691/6250) (313/5000) (11361/8000),
      ⟨(127834147/5000000), (2060633880893776403119103309/2749289681250000000000000000), (4199218750/21396276153), (5531868366130043284987775027769634073143/275126742719239983862500000000000000000), (21539711094863452807005999927479509046003/606516430860676037362500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-4009/6250)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(107/420), (43/168)⟩, ⟨(241729493761131127087/603798733678400000000), (441568529/1000000000)⟩, (6728113/5000000), (143919/100000), (64373/20000)⟩,
   ⟨(85092040363/183285978750), (78274129/50000000), (1482367/50000000)⟩, (127834147/5000000), (144033/100000), (40113/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip214Hull9
#print axioms Sharp.UniformTail.Strip214Hull9.hull_noisy
