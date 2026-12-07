module

public import UniformTail.Multi213.Strip213Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip213Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip213Hull4.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(71/280), (107/420)⟩ ⟨(-1373/3125), (-879/25000)⟩ (2669/20000) (46983/50000) (2163/5000) (17241/25000) (2669/20000) (3789/50000) (11361/8000),
      ⟨(280817853/10000000), (2090860597214816104219103309/2745081966060000000000000000), (8372750000/42526855539), (7244560844411795292212606780614801719674598401701/360776940288810459966879419631000000000000000000), (28288276415846598370371741413015069520080944357081/799930573628870642184299582859000000000000000000)⟩⟩,
    slabs := [⟨⟨(-1373/3125), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(71/280), (107/420)⟩, ⟨(55044655165024084567/142211000692800000000), (2288990907/5000000000)⟩, (14779887/10000000), (38661/25000), (161689/50000)⟩,
   ⟨(17969397647/35325482320), (6173483/4000000), (3567221/100000000)⟩, (280817853/10000000), (154641/100000), (161689/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip213Hull4
#print axioms Sharp.UniformTail.Strip213Hull4.hull_noisy
