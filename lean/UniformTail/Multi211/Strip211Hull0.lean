module

public import UniformTail.Multi211.Strip211Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip211Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip211Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(211/840), (53/210)⟩ ⟨(-20649/12500), (-42177/50000)⟩ (4143/50000) (96277/100000) (39517/100000) (67671/100000) (4143/50000) (461/10000) (15504189661823252488860653078658073771176789275640407/10905383876138255582476726471927883574112975000000000),
      ⟨(236694723/10000000), (2151974273891895506419103309/2736585464130000000000000000), (8321000000/43103819367), (2617293210744038734473643021721248590204749/128697619658029709784871500000000000000000), (228547638921919600170793245739959481535711/6252380515973852368967250000000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(211/840), (53/210)⟩, ⟨(711859244714668009/1952200000000000000), (1188112279/2500000000)⟩, (12457617/10000000), (146981/100000), (325347/100000)⟩,
   ⟨(48775241/100000000), (80836041/50000000), (2258913/100000000)⟩, (236694723/10000000), (147109/100000), (162087/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip211Hull0
#print axioms Sharp.UniformTail.Strip211Hull0.hull_noisy
