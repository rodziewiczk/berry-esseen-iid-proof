module

public import UniformTail.Multi213.Strip213Hull12Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip213Hull12
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip213Hull12.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(71/280), (107/420)⟩ ⟨(-1373/3125), (-879/25000)⟩ (13721/100000) (23449/25000) (20043/50000) (69227/100000) (13721/100000) (7687/100000) (11361/8000),
      ⟨(70353599/2500000), (2090860597214816104219103309/2745081966060000000000000000), (8372750000/42484105881), (52538592510473310334049283924581041888848096964604181273017/2675778003839338510549951380514376934882600000000000000000), (541540372456423286624835825945848537376372157419691810647571/15450598828203434065264167045893521102971000000000000000000)⟩⟩,
    slabs := [⟨⟨(-1373/3125), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(71/280), (107/420)⟩, ⟨(241729493761131127087/603798733678400000000), (441568529/1000000000)⟩, (3702821/2500000), (147267/100000), (324587/100000)⟩,
   ⟨(3929524145/8645055482), (218664043717/140892078928), (3664159/100000000)⟩, (70353599/2500000), (29483/20000), (10119/3125)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip213Hull12
#print axioms Sharp.UniformTail.Strip213Hull12.hull_noisy
