module

public import UniformTail.Multi209.Strip209Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip209Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip209Hull4.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(209/840), (1/4)⟩ ⟨(-16871/20000), (-879/25000)⟩ (6643/50000) (94039/100000) (20373/50000) (17299/25000) (6643/50000) (3647/50000) (139693/96000),
      ⟨(287016679/10000000), (11714117862163888405392081/14433756730000000000000000), (18750000/96404869), (38997604536414465090572226684864657949137580562853117211511/2005639477108486432926043473576831258291500000000000000000), (385650532389597994205963631305122843639038280636956743637/10888351748665442830297173333964679749250000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(209/840), (1/4)⟩, ⟨(241729493761131127087/593550545796800000000), (441568529/1000000000)⟩, (15106141/10000000), (148807/100000), (164077/50000)⟩,
   ⟨(1985666846/4322527741), (5539057661/3532548232), (3595131/100000000)⟩, (287016679/10000000), (18601/12500), (81741/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip209Hull4
#print axioms Sharp.UniformTail.Strip209Hull4.hull_noisy
