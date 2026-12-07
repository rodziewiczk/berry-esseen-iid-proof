module

public import UniformTail.Multi240.Strip240Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip240Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip240Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(2/7), (241/840)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (5503/50000) (94651/100000) (1867/5000) (1571/2500) (5503/50000) (7209/100000) (1583735937791663088328927542412359969417470936256500350723/1217148218581901495242892275694033983152923440087500000000),
      ⟨(206816083/10000000), (1351987808641744174519103309/2849595366240000000000000000), (9022437500/42885776619), (344437787586499148154183422953623999719/15444086288843236449600000000000000000), (1786346427956171588260486671524062959818113/52457802918354816418296000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(2/7), (241/840)⟩, ⟨(207323360697569219403/518440000000000000000), (9642064131/20000000000)⟩, (10885057/10000000), (28733/20000), (146481/50000)⟩,
   ⟨(798451179/1507722416), (143792171/100000000), (2753341/100000000)⟩, (206816083/10000000), (143699/100000), (29247/10000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip240Hull1
#print axioms Sharp.UniformTail.Strip240Hull1.hull_noisy
