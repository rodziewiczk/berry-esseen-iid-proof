module

public import UniformTail.Multi223.Strip223Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip223Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip223Hull4.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(223/840), (4/15)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (12871/100000) (93957/100000) (18821/50000) (33231/50000) (12871/100000) (7713/100000) (699972925659536879652162397089378527394511731373942148813/513438392465099758695289203953788250039757009724250000000),
      ⟨(254004977/10000000), (256928156361345584745586187/397994974920000000000000000), (176000000/869868261), (2053753569860399034781156815815153000159028038897/99461699463836713927791441678000000000000000000), (944963289513186832507069781874359409243641558821/27424628342734554019665528222000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(223/840), (4/15)⟩, ⟨(93195845182325050865343/223751077022720000000000), (179445299/400000000)⟩, (13368683/10000000), (28543/20000), (311881/100000)⟩,
   ⟨(2120494236/4444136143), (149579589/100000000), (3347971/100000000)⟩, (254004977/10000000), (142703/100000), (155393/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip223Hull4
#print axioms Sharp.UniformTail.Strip223Hull4.hull_noisy
