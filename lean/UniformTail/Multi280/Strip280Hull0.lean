module

public import UniformTail.Multi280.Strip280Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip280Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip280Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(1/3), (281/840)⟩ ⟨(-36251/25000), (-71499/100000)⟩ (9061/100000) (761/800) (8411/25000) (2779/5000) (9061/100000) (1447/20000) (9876620296783/8400000000000),
      ⟨(69080979/5000000), (552270457500156130519103309/2972489487030000000000000000), (9817437500/43175146707), (55610092333596774359883834121869406191/2154220417728588261500000000000000000), (2640263911733643312421311716372966131408099/81665978513029751835345750000000000000000)⟩⟩,
    slabs := [⟨⟨(-36251/25000), (-71499/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(1/3), (281/840)⟩, ⟨(1071859244714668009/3050312500000000000), (4892295639/10000000000)⟩, (3635841/5000000), (17551/12500), (256883/100000)⟩,
   ⟨(29866647/50000000), (129324601/100000000), (2097173/100000000)⟩, (69080979/5000000), (17557/12500), (256111/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip280Hull0
#print axioms Sharp.UniformTail.Strip280Hull0.hull_noisy
