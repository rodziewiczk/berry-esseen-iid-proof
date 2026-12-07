module

public import UniformTail.Multi228.Strip228Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip228Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip228Hull4.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(19/70), (229/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (13317/100000) (11721/12500) (41131/100000) (67139/100000) (13317/100000) (8181/100000) (11361/8000),
      ⟨(31028273/1250000), (150960763056747326156282119/255039192450000000000000000), (2186234375/10648627668), (1371011836017414539552969096414765707749922368731/65501722864226444774840022675500000000000000000), (221436007184281718658399815876300318064365749671661/6499225432028075189246688036673500000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(19/70), (229/840)⟩, ⟨(711859244714668009/1952200000000000000), (4767213923/10000000000)⟩, (1633067/1250000), (75309/50000), (308883/100000)⟩,
   ⟨(9202662705/18002740702), (146760871/100000000), (213363/6250000)⟩, (31028273/1250000), (150679/100000), (9647/3125)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip228Hull4
#print axioms Sharp.UniformTail.Strip228Hull4.hull_noisy
