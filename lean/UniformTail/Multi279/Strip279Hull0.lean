module

public import UniformTail.Multi279.Strip279Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip279Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip279Hull0.txt"
private theorem count : cells.length = 2 := by decide +kernel
private def lookup (i : Fin 2) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 2) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 2 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(93/280), (1/3)⟩ ⟨(-145613/100000), (-71499/100000)⟩ (9151/100000) (9509/10000) (6749/20000) (2789/5000) (9151/100000) (227/3125) (11785113019/10000000000),
      ⟨(34975257/2500000), (81138829293027975945586187/424264068720000000000000000), (100000000/440454231), (107108665187102862011262621431750081801/4168372618503393108000000000000000000), (122333952279676476811163168660243672911/3779185444335092172000000000000000000)⟩⟩,
    slabs := [⟨⟨(-145613/100000), (-71499/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(93/280), (1/3)⟩, ⟨(1071859244714668009/3050312500000000000), (4892295639/10000000000)⟩, (1840803/2500000), (140509/100000), (128747/50000)⟩,
   ⟨(59456913/100000000), (64800443/50000000), (1060641/50000000)⟩, (34975257/2500000), (140527/100000), (256977/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip279Hull0
#print axioms Sharp.UniformTail.Strip279Hull0.hull_noisy
