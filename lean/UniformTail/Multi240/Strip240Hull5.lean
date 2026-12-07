module

public import UniformTail.Multi240.Strip240Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip240Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip240Hull5.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(2/7), (241/840)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (6727/50000) (23379/25000) (39737/100000) (32603/50000) (6727/50000) (4403/50000) (132971/96000),
      ⟨(227905551/10000000), (1351987808641744174519103309/2849595366240000000000000000), (90224375/426248109), (4440268410831347276012390435538143226833/204855648071806787832000000000000000000), (30951715184197210279953344914799017672567/934691760136134106747200000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(2/7), (241/840)⟩, ⟨(69820598821888108729/195220000000000000000), (4793612291/10000000000)⟩, (11995029/10000000), (74223/50000), (297903/100000)⟩,
   ⟨(32902668907/63324341472), (140885647/100000000), (33451/1000000)⟩, (227905551/10000000), (148471/100000), (148361/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip240Hull5
#print axioms Sharp.UniformTail.Strip240Hull5.hull_noisy
