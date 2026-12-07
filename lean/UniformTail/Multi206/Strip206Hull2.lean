module

public import UniformTail.Multi206.Strip206Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip206Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip206Hull2.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(103/420), (69/280)⟩ ⟨(-16871/20000), (-879/25000)⟩ (2377/20000) (3789/4000) (41861/100000) (67449/100000) (2377/20000) (1271/20000) (764384054208905128733979951791841460916054807511184914481/531077113232894013414358610085748494335002712637500000000),
      ⟨(8813929/312500), (256512209902454890213233701/301651703150000000000000000), (181987500/948065867), (5480715808563466218436180856084924461537227994419/281652626620731548416508979596500000000000000000), (86486524658779758407124321532097577191504718166443/2376361573584401365033608681345250000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(103/420), (69/280)⟩, ⟨(72694968610474829089/195220000000000000000), (9295919081/20000000000)⟩, (463891/312500), (9469/6250), (16307/5000)⟩,
   ⟨(4193571851/8888272286), (159939887/100000000), (651717/20000000)⟩, (8813929/312500), (75759/50000), (40743/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip206Hull2
#print axioms Sharp.UniformTail.Strip206Hull2.hull_noisy
