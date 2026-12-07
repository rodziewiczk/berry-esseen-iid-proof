module

public import UniformTail.Multi231.Strip231Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip231Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip231Hull0.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(11/40), (29/105)⟩ ⟨(-32967/20000), (-41699/50000)⟩ (10121/100000) (95223/100000) (38293/100000) (32643/50000) (10121/100000) (393/6250) (2351334394890230699568588597969321751537297858911893/1761722577595928042270038057642332144971700000000000),
      ⟨(21238143/1000000), (1580452149221101484419103309/2816806703130000000000000000), (4408000000/21477712977), (61660299765290250773156851283751486943847/2874589947646529282509500000000000000000), (341596503423133617245161642912745681836859/9893715836857871686179750000000000000000)⟩⟩,
    slabs := [⟨⟨(-32967/20000), (-41699/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(11/40), (29/105)⟩, ⟨(69820598821888108729/195220000000000000000), (9595314011/20000000000)⟩, (1117797/1000000), (3631/2500), (305111/100000)⟩,
   ⟨(25113281/50000000), (149213711/100000000), (1297703/50000000)⟩, (21238143/1000000), (36307/25000), (7597/2500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip231Hull0
#print axioms Sharp.UniformTail.Strip231Hull0.hull_noisy
