module

public import UniformTail.Multi242.Strip242Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip242Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip242Hull5.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(121/420), (81/280)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (6537/50000) (46827/50000) (39147/100000) (64567/100000) (6537/50000) (8673/100000) (132971/96000),
      ⟨(55528849/2500000), (144848761108296085813233701/317401559580000000000000000), (111937500/526813063), (2658835158289198231781877770535837652546123/120819036753122423419431000000000000000000), (600892103182070135863898135375980540422161/18112534593000586584489000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(121/420), (81/280)⟩, ⟨(69820598821888108729/195220000000000000000), (4793612291/10000000000)⟩, (2922571/2500000), (18431/12500), (73771/25000)⟩,
   ⟨(25259068754/47610233937), (14040011/10000000), (3238417/100000000)⟩, (55528849/2500000), (4607/3125), (147127/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip242Hull5
#print axioms Sharp.UniformTail.Strip242Hull5.hull_noisy
