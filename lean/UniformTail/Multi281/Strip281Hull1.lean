module

public import UniformTail.Multi281.Strip281Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip281Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip281Hull1.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(281/840), (47/140)⟩ ⟨(597/10000), (107049/100000)⟩ (1841/20000) (5939/6250) (167/500) (55339/100000) (1841/20000) (3693/50000) (821163124249/700000000000),
      ⟨(138886523/10000000), (19881081159041349237744567/110189231180000000000000000), (546375000/2397911383), (1079869033235766788312991388415816410331/41701044333002353663000000000000000000), (97311631909779662501510715133457949059937/3015184835148522911483000000000000000000)⟩⟩,
    slabs := [⟨⟨(597/10000), (107049/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(281/840), (47/140)⟩, ⟨(1071859244714668009/3050312500000000000), (4892295639/10000000000)⟩, (7309817/10000000), (14001/10000), (51121/20000)⟩,
   ⟨(59710681/100000000), (32182997/25000000), (1063033/50000000)⟩, (138886523/10000000), (140051/100000), (51019/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip281Hull1
#print axioms Sharp.UniformTail.Strip281Hull1.hull_noisy
