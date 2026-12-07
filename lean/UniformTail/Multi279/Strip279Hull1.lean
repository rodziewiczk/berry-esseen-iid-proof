module

public import UniformTail.Multi279.Strip279Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip279Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip279Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(93/280), (1/3)⟩ ⟨(-143/200), (5971/100000)⟩ (2417/20000) (46789/50000) (1423/4000) (7217/12500) (2417/20000) (1901/20000) (11785113019/10000000000),
      ⟨(1659327/100000), (81138829293027975945586187/424264068720000000000000000), (50000000/218739663), (9638821241972742156007189623432214747541/393188895594738963376800000000000000000), (148986806710018957569895073202634049149/4780393704317392932000000000000000000)⟩⟩,
    slabs := [⟨⟨(-143/200), (5971/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(93/280), (1/3)⟩, ⟨(1071859244714668009/3050312500000000000), (4892295639/10000000000)⟩, (87333/100000), (4496/3125), (261129/100000)⟩,
   ⟨(56089129/100000000), (125995817/100000000), (695593/25000000)⟩, (1659327/100000), (71939/50000), (260199/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip279Hull1
#print axioms Sharp.UniformTail.Strip279Hull1.hull_noisy
