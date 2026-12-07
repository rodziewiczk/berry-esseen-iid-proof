module

public import UniformTail.Multi202.Strip202Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip202Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip202Hull2.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(101/420), (29/120)⟩ ⟨(-3517/100000), (137133/100000)⟩ (10711/100000) (19061/20000) (40899/100000) (68001/100000) (10711/100000) (5553/100000) (643184045269103320233258352827968384063699167176401/440566015064710034604340155408417632300046000000000),
      ⟨(279877239/10000000), (348268549359464688045586187/385283986200000000000000000), (82468750/436571469), (73427669177451672434056692568069605383341/3850157640944005924962000000000000000000), (21547698588834106774919150195848426254821/585715979781863781378000000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (137133/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(101/420), (29/120)⟩, ⟨(711859244714668009/1952200000000000000), (4730596173/10000000000)⟩, (14730381/10000000), (149401/100000), (331743/100000)⟩,
   ⟨(44603101/100000000), (81829749/50000000), (1492059/50000000)⟩, (279877239/10000000), (14943/10000), (41367/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip202Hull2
#print axioms Sharp.UniformTail.Strip202Hull2.hull_noisy
