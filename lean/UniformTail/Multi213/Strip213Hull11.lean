module

public import UniformTail.Multi213.Strip213Hull11Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip213Hull11
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip213Hull11.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(71/280), (107/420)⟩ ⟨(-12829/20000), (-8787/20000)⟩ (13429/100000) (93929/100000) (1003/2500) (2167/3125) (13429/100000) (1507/20000) (11361/8000),
      ⟨(55719533/2000000), (2090860597214816104219103309/2745081966060000000000000000), (1046593750/5314659021), (287774183554920317711472249585067625421067963590959556869393/14657480415090895832156768166748224462111000000000000000000), (1130829453993840272708509704170750908157654786525209812279661/32317910545810324781690465107369576721493000000000000000000)⟩⟩,
    slabs := [⟨⟨(-12829/20000), (-8787/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(71/280), (107/420)⟩, ⟨(241729493761131127087/603798733678400000000), (441568529/1000000000)⟩, (2932607/2000000), (147439/100000), (325767/100000)⟩,
   ⟨(3929524145/8645055482), (218664043717/140892078928), (448619/12500000)⟩, (55719533/2000000), (36887/25000), (324199/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip213Hull11
#print axioms Sharp.UniformTail.Strip213Hull11.hull_noisy
