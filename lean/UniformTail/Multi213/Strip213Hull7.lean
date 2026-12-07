module

public import UniformTail.Multi213.Strip213Hull7Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip213Hull7
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip213Hull7.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(71/280), (107/420)⟩ ⟨(-16871/20000), (-4009/6250)⟩ (2267/20000) (2964/3125) (19481/50000) (6817/10000) (2267/20000) (1277/20000) (11361/8000),
      ⟨(52110711/2000000), (2090860597214816104219103309/2745081966060000000000000000), (523296875/2672283159), (67252504937376186216297343774428571123/3360549460641353931720000000000000000), (1348054615337036725922760682193103111311191/37943284528271669479653000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-4009/6250)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(71/280), (107/420)⟩, ⟨(241729493761131127087/593550545796800000000), (441568529/1000000000)⟩, (2742669/2000000), (36313/25000), (10107/3125)⟩,
   ⟨(2035189531/4357272962), (4898421/3125000), (190401/6250000)⟩, (52110711/2000000), (145347/100000), (40307/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip213Hull7
#print axioms Sharp.UniformTail.Strip213Hull7.hull_noisy
