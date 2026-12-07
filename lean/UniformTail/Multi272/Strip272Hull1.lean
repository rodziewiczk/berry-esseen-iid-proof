module

public import UniformTail.Multi272.Strip272Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip272Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip272Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(34/105), (13/40)⟩ ⟨(-74313/100000), (128/3125)⟩ (12817/100000) (2333/2500) (4559/12500) (59419/100000) (12817/100000) (4863/50000) (239658470183/200000000000),
      ⟨(178496279/10000000), (10857833580451964116176243/46837484990000000000000000), (1828125/8084738), (3780958207400826746200606028652277340211/159392120526406507263500000000000000000), (5985607360369668204275195025622644256353/191479105417113998061500000000000000000)⟩⟩,
    slabs := [⟨⟨(-74313/100000), (128/3125)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(34/105), (13/40)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (9394541/10000000), (2897/2000), (267739/100000)⟩,
   ⟨(84531/156250), (25577729/20000000), (372893/12500000)⟩, (178496279/10000000), (72397/50000), (266903/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip272Hull1
#print axioms Sharp.UniformTail.Strip272Hull1.hull_noisy
