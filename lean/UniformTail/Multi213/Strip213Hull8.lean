module

public import UniformTail.Multi213.Strip213Hull8Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip213Hull8
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip213Hull8.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(71/280), (107/420)⟩ ⟨(-12829/20000), (-8787/20000)⟩ (13439/100000) (93931/100000) (40121/100000) (69433/100000) (13439/100000) (7563/100000) (11361/8000),
      ⟨(279881533/10000000), (2090860597214816104219103309/2745081966060000000000000000), (523296875/2657259171), (74654829603848662895485682800892314487617889152835441156257/3769026433650481982447755010172525364623000000000000000000), (41788835562653158849680115758411570447742589626322981191956433/1187224922231768709076010204214711788283561000000000000000000)⟩⟩,
    slabs := [⟨⟨(-12829/20000), (-8787/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(71/280), (107/420)⟩, ⟨(241729493761131127087/593550545796800000000), (441568529/1000000000)⟩, (14730607/10000000), (73763/50000), (325767/100000)⟩,
   ⟨(4053427872/8724690215), (220062411925/140892078928), (224469/6250000)⟩, (279881533/10000000), (36887/25000), (64879/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip213Hull8
#print axioms Sharp.UniformTail.Strip213Hull8.hull_noisy
