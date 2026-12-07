module

public import UniformTail.Multi238.Strip238Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip238Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip238Hull5.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(17/60), (239/840)⟩ ⟨(-13/1000), (31269/25000)⟩ (11147/100000) (94649/100000) (38071/100000) (6427/10000) (11147/100000) (1433/20000) (147893204751949161169901719701053926762948990947611/113102556822714611243360857911269537771800000000000),
      ⟨(209225549/10000000), (1401217092688823576719103309/2842480211130000000000000000), (4488718750/21432349071), (7351666193476449730818455764232519955167/338572365186462187143300000000000000000), (117126643004156499292953270130327690981/3466986736575419542380000000000000000)⟩⟩,
    slabs := [⟨⟨(-13/1000), (31269/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(17/60), (239/840)⟩, ⟨(69820598821888108729/195220000000000000000), (4814639277/10000000000)⟩, (11011871/10000000), (145091/100000), (148979/50000)⟩,
   ⟨(25141631/50000000), (28926587/20000000), (1400569/50000000)⟩, (209225549/10000000), (1451/1000), (37097/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip238Hull5
#print axioms Sharp.UniformTail.Strip238Hull5.hull_noisy
