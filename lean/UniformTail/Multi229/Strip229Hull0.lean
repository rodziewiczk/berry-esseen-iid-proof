module

public import UniformTail.Multi229.Strip229Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip229Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip229Hull0.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(229/840), (23/84)⟩ ⟨(-32967/20000), (-41699/50000)⟩ (1241/12500) (11917/12500) (19169/50000) (32741/50000) (1241/12500) (6099/100000) (133788101733034044365303807941275995171399517293587/99643856450725657459845239233499658582726000000000),
      ⟨(214352851/10000000), (1633642897478180886619103309/2809248120630000000000000000), (8768750000/42970879917), (647685190276214116102660877307498323204359/30335860885844274132696187500000000000000), (8026896525871680393627727852770761043613/230962545258950111323500000000000000000)⟩⟩,
    slabs := [⟨⟨(-32967/20000), (-41699/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(229/840), (23/84)⟩, ⟨(69820598821888108729/195220000000000000000), (9595314011/20000000000)⟩, (11281729/10000000), (29053/20000), (306599/100000)⟩,
   ⟨(25047479/50000000), (75209921/50000000), (2560363/100000000)⟩, (214352851/10000000), (72609/50000), (305713/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip229Hull0
#print axioms Sharp.UniformTail.Strip229Hull0.hull_noisy
