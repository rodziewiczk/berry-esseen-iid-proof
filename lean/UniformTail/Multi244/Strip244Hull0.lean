module

public import UniformTail.Multi244.Strip244Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip244Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip244Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(61/210), (7/24)⟩ ⟨(-161541/100000), (-16333/20000)⟩ (199/2000) (95129/100000) (1147/3125) (62687/100000) (199/2000) (1329/20000) (470504740651659801139622603298123069206575702614193/365474327834223267148030284416804782753420000000000),
      ⟨(189431007/10000000), (179452888098226481445586187/409076704350000000000000000), (46484375/219438207), (268757702785964974416769339650885543997/11898825953619098928937500000000000000), (79168099544532899560645950577362594041/2340880129590016036500000000000000000)⟩⟩,
    slabs := [⟨⟨(-161541/100000), (-16333/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(61/210), (7/24)⟩, ⟨(69820598821888108729/195220000000000000000), (9642064131/20000000000)⟩, (9970053/10000000), (35709/25000), (291237/100000)⟩,
   ⟨(3287079/6250000), (28661113/20000000), (617977/25000000)⟩, (189431007/10000000), (71429/50000), (290101/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip244Hull0
#print axioms Sharp.UniformTail.Strip244Hull0.hull_noisy
