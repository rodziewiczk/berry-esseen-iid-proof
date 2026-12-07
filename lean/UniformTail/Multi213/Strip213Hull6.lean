module

public import UniformTail.Multi213.Strip213Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip213Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip213Hull6.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(71/280), (107/420)⟩ ⟨(-16871/20000), (-879/25000)⟩ (11003/100000) (47447/50000) (7163/20000) (16/25) (11003/100000) (3111/50000) (424707109562716808253670614395266148277737884265949172478301863/301572179032153998981649765129952322063903103476656700000000000),
      ⟨(259989521/10000000), (2090860597214816104219103309/2745081966060000000000000000), (2093187500/10698689547), (1005240596773846663272165883766507740213010344922189/49040502774571192161264897686469000000000000000000), (1171762251482149105710388156413828960448128134293/32325783256764205574487014926200000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(71/280), (107/420)⟩, ⟨(1239025825575897012889/2908416000000000000000), (4444136143/10000000000)⟩, (13683659/10000000), (69099/50000), (19631/6250)⟩,
   ⟨(4193571851/8888272286), (78461727/50000000), (739933/25000000)⟩, (259989521/10000000), (17287/12500), (313173/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip213Hull6
#print axioms Sharp.UniformTail.Strip213Hull6.hull_noisy
