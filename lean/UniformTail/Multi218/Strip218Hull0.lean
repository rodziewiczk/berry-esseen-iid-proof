module

public import UniformTail.Multi218.Strip218Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip218Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip218Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(109/420), (73/280)⟩ ⟨(-20649/12500), (-41833/50000)⟩ (9323/100000) (19149/20000) (9839/25000) (67083/100000) (9323/100000) (2693/50000) (25812564279948435661130426132633864208410219377977/18586669585150388172880432936083391211392000000000),
      ⟨(230639157/10000000), (71923252928133985137744567/102439006250000000000000000), (236109375/1194589816), (72604199492991734896197252211957055061/3521757483758688805859375000000000000), (2028594805038564972597636567937892411763/56841534121402566462500000000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-41833/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(109/420), (73/280)⟩, ⟨(711859244714668009/1952200000000000000), (596849923/1250000000)⟩, (12138903/10000000), (146897/100000), (39789/12500)⟩,
   ⟨(9775557/20000000), (15670529/10000000), (77577/3125000)⟩, (230639157/10000000), (146899/100000), (15859/5000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip218Hull0
#print axioms Sharp.UniformTail.Strip218Hull0.hull_noisy
