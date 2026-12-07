module

public import UniformTail.Multi238.Strip238Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip238Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip238Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(17/60), (239/840)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (2331/20000) (47173/50000) (3729/10000) (631/1000) (2331/20000) (3787/50000) (519179481184699507742177135334555894812777186033278993705968721/396973021297415359919666895629198214629115194292448800000000000),
      ⟨(108156493/5000000), (1401217092688823576719103309/2842480211130000000000000000), (8977437500/42810073677), (55135141846863244433287068837388640920710443651729/2498249942678625068442454021266750000000000000000), (21555261598957065492584071468785704187229866769/634683929606815726255867562250000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(17/60), (239/840)⟩, ⟨(208638687300923246667/531884000000000000000), (4814639277/10000000000)⟩, (5692447/5000000), (143187/100000), (295361/100000)⟩,
   ⟨(4724564581/9057755610), (17984827/12500000), (2925003/100000000)⟩, (108156493/5000000), (143301/100000), (294031/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip238Hull1
#print axioms Sharp.UniformTail.Strip238Hull1.hull_noisy
