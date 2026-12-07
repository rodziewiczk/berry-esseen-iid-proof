module

public import UniformTail.Multi262.Strip262Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip262Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip262Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(131/420), (263/840)⟩ ⟨(2101/100000), (57263/50000)⟩ (1261/12500) (94813/100000) (35037/100000) (59203/100000) (1261/12500) (1477/20000) (688136941839/560000000000),
      ⟨(166525861/10000000), (78960650836715522756282119/265603845780000000000000000), (474221875/2151878463), (3370623459896058782832678067141799460461/140207143134412101111000000000000000000), (1618334034159860252564455414108192647577/49278496784461317118200000000000000000)⟩⟩,
    slabs := [⟨⟨(2101/100000), (57263/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(131/420), (263/840)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (8764519/10000000), (28207/20000), (54661/20000)⟩,
   ⟨(2772573/5000000), (13526447/10000000), (120457/5000000)⟩, (166525861/10000000), (141077/100000), (272437/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip262Hull2
#print axioms Sharp.UniformTail.Strip262Hull2.hull_noisy
