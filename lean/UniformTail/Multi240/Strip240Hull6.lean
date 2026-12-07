module

public import UniformTail.Multi240.Strip240Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip240Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip240Hull6.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(2/7), (241/840)⟩ ⟨(-13/1000), (124131/100000)⟩ (5537/50000) (23663/25000) (37777/100000) (2553/4000) (5537/50000) (3597/50000) (17386249947275912886881346667519594770138265002497/13368637380326163536563091813981573431131250000000),
      ⟨(205409589/10000000), (1351987808641744174519103309/2849595366240000000000000000), (9022437500/42878484243), (2138981980852186165850094690237051748981/97662175064620333272000000000000000000), (2250718836286236315649784907305912934781/66753190657149550948800000000000000000)⟩⟩,
    slabs := [⟨⟨(-13/1000), (124131/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(2/7), (241/840)⟩, ⟨(69820598821888108729/195220000000000000000), (9642064131/20000000000)⟩, (10811031/10000000), (144617/100000), (11817/4000)⟩,
   ⟨(50692129/100000000), (71891929/50000000), (2769877/100000000)⟩, (205409589/10000000), (144639/100000), (294593/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip240Hull6
#print axioms Sharp.UniformTail.Strip240Hull6.hull_noisy
