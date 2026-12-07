module

public import UniformTail.Multi234.Strip234Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip234Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip234Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(39/140), (47/168)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (257/2000) (23473/25000) (39817/100000) (65571/100000) (257/2000) (254/3125) (9956876864224481711298903424673342207345145482326249488787/7534022063428764004930418734759974938764204929919500000000),
      ⟨(29104257/1250000), (1502316636922982381119103309/2827957522950000000000000000), (1777187500/8533580643), (1674227125206392001095648607724438875280934428871/78317775146847059517886815136500000000000000000), (3613352810791352226973611886089312912313396393163/106906732704213987799741204609500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(39/140), (47/168)⟩, ⟨(86075734316437531965363/223508800000000000000000), (9487800821/20000000000)⟩, (1531803/1250000), (148307/100000), (301681/100000)⟩,
   ⟨(930696707/1811551122), (144424029/100000000), (649477/20000000)⟩, (29104257/1250000), (148293/100000), (301509/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip234Hull3
#print axioms Sharp.UniformTail.Strip234Hull3.hull_noisy
