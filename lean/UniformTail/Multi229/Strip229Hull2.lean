module

public import UniformTail.Multi229.Strip229Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip229Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip229Hull2.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(229/840), (23/84)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (2669/20000) (2929/3125) (5141/12500) (67041/100000) (2669/20000) (8311/100000) (132971/96000),
      ⟨(123833621/5000000), (1633642897478180886619103309/2809248120630000000000000000), (70150000/340763787), (1936380862226143234756825281863558800287067734491/91500107575356740818989047557828125000000000000), (120533978310934957661546673271232408742777850452607/3547278697003001884394502958253250000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(229/840), (23/84)⟩, ⟨(69820598821888108729/195220000000000000000), (9560506209/20000000000)⟩, (6517559/5000000), (30113/20000), (1237/400)⟩,
   ⟨(18528072447/35325482320), (146212659/100000000), (27293/800000)⟩, (123833621/5000000), (150731/100000), (307811/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip229Hull2
#print axioms Sharp.UniformTail.Strip229Hull2.hull_noisy
