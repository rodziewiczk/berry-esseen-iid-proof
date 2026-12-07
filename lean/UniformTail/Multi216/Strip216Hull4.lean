module

public import UniformTail.Multi216.Strip216Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip216Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip216Hull4.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(9/35), (31/120)⟩ ⟨(-16871/20000), (-879/25000)⟩ (5769/50000) (47303/50000) (143/400) (8093/12500) (5769/50000) (833/12500) (4894894386471943225617672847027984553123968458976335907/3510676365319268558606735248996159436823405270000000000),
      ⟨(129071807/5000000), (25984944055671389622326017/35813307240000000000000000), (5562500/28140399), (117022545510642285286891174966538647894113509/5678369189929705041625049040000000000000000), (10750376262157628197950453807924929632547858917123/301261071968850484346746616574000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(9/35), (31/120)⟩, ⟨(1239025825575897012889/2908416000000000000000), (4444136143/10000000000)⟩, (6793253/5000000), (69099/50000), (156679/50000)⟩,
   ⟨(4193571851/8888272286), (77334029/50000000), (3071959/100000000)⟩, (129071807/5000000), (34561/25000), (312439/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip216Hull4
#print axioms Sharp.UniformTail.Strip216Hull4.hull_noisy
