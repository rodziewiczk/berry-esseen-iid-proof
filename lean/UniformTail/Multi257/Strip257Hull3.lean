module

public import UniformTail.Multi257.Strip257Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip257Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip257Hull3.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(257/840), (43/140)⟩ ⟨(1407/100000), (116531/100000)⟩ (10289/100000) (94781/100000) (35549/100000) (7533/12500) (10289/100000) (367/5000) (6553267551392034771846187084999283419678821327422333/5264455100509368378324774811753072210773762500000000),
      ⟨(43615431/2500000), (107675781273229917313233701/322916397860000000000000000), (260687500/1194602899), (421156408040749470265981984940245776861901/17871170587431399480473000000000000000000), (297581374474449058393266231771820111310859/9008328886539306819593000000000000000000)⟩⟩,
    slabs := [⟨⟨(1407/100000), (116531/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(257/840), (43/140)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (2295549/2500000), (35377/25000), (278071/100000)⟩,
   ⟨(54382549/100000000), (137135469/100000000), (620349/25000000)⟩, (43615431/2500000), (141593/100000), (69331/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip257Hull3
#print axioms Sharp.UniformTail.Strip257Hull3.hull_noisy
