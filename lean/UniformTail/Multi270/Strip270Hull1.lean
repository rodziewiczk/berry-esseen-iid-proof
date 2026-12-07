module

public import UniformTail.Multi270.Strip270Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip270Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip270Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(9/28), (271/840)⟩ ⟨(-37689/50000), (1693/50000)⟩ (1629/12500) (18649/20000) (7359/20000) (11979/20000) (1629/12500) (9787/100000) (2023022176727/1680000000000),
      ⟨(91124703/5000000), (719187593535553141519103309/2945113538220000000000000000), (9637437500/42758009217), (169598494822189012474451021255734586289713/7218059187089695535661000000000000000000), (5285752730437626393785261151628952685760313/168942889967016488323917000000000000000000)⟩⟩,
    slabs := [⟨⟨(-37689/50000), (1693/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(9/28), (271/840)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (4796037/5000000), (29033/20000), (67421/25000)⟩,
   ⟨(53528469/100000000), (128438317/100000000), (3043063/100000000)⟩, (91124703/5000000), (29041/20000), (268837/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip270Hull1
#print axioms Sharp.UniformTail.Strip270Hull1.hull_noisy
