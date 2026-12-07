module

public import UniformTail.Multi235.Strip235Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip235Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip235Hull2.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(47/168), (59/210)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (13429/100000) (93593/100000) (40383/100000) (1653/2500) (13429/100000) (8633/100000) (12961/9600),
      ⟨(237647801/10000000), (1476711628846942680019103309/2831624975340000000000000000), (1781800000/8521857099), (8886032239874712139296212102026450330202387661821/411883789835081057926795045683000000000000000000), (6056290325916280976840209001700848996483368179938419/180447698950227997472276033853639000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(47/168), (59/210)⟩, ⟨(83402281756707328692867/228886400000000000000000), (4793612291/10000000000)⟩, (12507779/10000000), (149443/100000), (151447/50000)⟩,
   ⟨(75674782023/142389264992), (143223629/100000000), (676061/20000000)⟩, (237647801/10000000), (18687/12500), (75463/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip235Hull2
#print axioms Sharp.UniformTail.Strip235Hull2.hull_noisy
