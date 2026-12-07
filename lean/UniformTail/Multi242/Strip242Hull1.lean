module

public import UniformTail.Multi242.Strip242Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip242Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip242Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(121/420), (81/280)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (2271/20000) (94461/100000) (18723/50000) (31539/50000) (2271/20000) (751/10000) (332235852419386651000566457705570162907223267585603110633/256767649211001440336773401232477346052072191817187500000),
      ⟨(206619851/10000000), (144848761108296085813233701/317401559580000000000000000), (1007437500/4761591709), (54777098498346973938511658929595167157775400921/2451639522268382738751882641400000000000000000), (5763365589941555945517721939281498663635082316913/170586198090870191259852691413000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(121/420), (81/280)⟩, ⟨(207323360697569219403/518440000000000000000), (9642064131/20000000000)⟩, (10874729/10000000), (144067/100000), (72911/25000)⟩,
   ⟨(1614665537/3048255645), (142455523/100000000), (2824659/100000000)⟩, (206619851/10000000), (144041/100000), (72911/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip242Hull1
#print axioms Sharp.UniformTail.Strip242Hull1.hull_noisy
