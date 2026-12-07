module

public import UniformTail.Multi214.Strip214Hull11Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip214Hull11
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip214Hull11.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(107/420), (43/168)⟩ ⟨(-1373/3125), (-879/25000)⟩ (3417/25000) (23451/25000) (39589/100000) (69031/100000) (3417/25000) (3853/50000) (11361/8000),
      ⟨(278958399/10000000), (2060633880893776403119103309/2749289681250000000000000000), (8398437500/42494818653), (2738281314324911878403725984847617009968547181132401205761/138683157488568857378749505557583596162500000000000000000), (117407592882978254721635232949545739801418017332913904649853/3352162108437946871402238117921443036737500000000000000000)⟩⟩,
    slabs := [⟨⟨(-1373/3125), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(107/420), (43/168)⟩, ⟨(241729493761131127087/603798733678400000000), (441568529/1000000000)⟩, (14682021/10000000), (146309/100000), (10119/3125)⟩,
   ⟨(3929524145/8645055482), (218664043717/140892078928), (3639867/100000000)⟩, (278958399/10000000), (146357/100000), (80661/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip214Hull11
#print axioms Sharp.UniformTail.Strip214Hull11.hull_noisy
