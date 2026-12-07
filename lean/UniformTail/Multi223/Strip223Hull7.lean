module

public import UniformTail.Multi223.Strip223Hull7Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip223Hull7
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip223Hull7.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(223/840), (4/15)⟩ ⟨(-981/50000), (132297/100000)⟩ (5871/50000) (94609/100000) (813/2000) (13483/20000) (5871/50000) (863/12500) (148365303972058728113349877031474072086312893903/108744539888858692543675056062498451964250000000),
      ⟨(240865033/10000000), (256928156361345584745586187/397994974920000000000000000), (176000000/872429463), (434978159555434770174700224249993807857/21417656401281976998000000000000000000), (138589917739139961746751438625445857307/4011910028556545158800000000000000000)⟩⟩,
    slabs := [⟨⟨(-981/50000), (132297/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(223/840), (4/15)⟩, ⟨(711859244714668009/1952200000000000000), (2389220807/5000000000)⟩, (12677107/10000000), (149619/100000), (78619/25000)⟩,
   ⟨(47170971/100000000), (37812921/25000000), (3063393/100000000)⟩, (240865033/10000000), (14961/10000), (156683/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip223Hull7
#print axioms Sharp.UniformTail.Strip223Hull7.hull_noisy
