module

public import UniformTail.Multi219.Strip219Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip219Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip219Hull3.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(73/280), (11/42)⟩ ⟨(-83667/100000), (-107/5000)⟩ (11503/100000) (94691/100000) (38801/100000) (3233/5000) (11503/100000) (3323/50000) (7995074386858869724944111821839956410222810046299742593/5786043095992129841267770021644657257694579960410156250),
      ⟨(6242393/250000), (1912801519463577897619103309/2769927797070000000000000000), (8525000000/42760798983), (4246184160045424352845040826550959139513462413613/206766612694371374699559029563500000000000000000), (23513252801727352288919025378445923241975966761049/661465763728616408032426311105750000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(73/280), (11/42)⟩, ⟨(5489930651635849485027/13969300000000000000000), (4688342483/10000000000)⟩, (328547/250000), (145291/100000), (155241/50000)⟩,
   ⟨(2176487537/4486132475), (2396851/1562500), (3036737/100000000)⟩, (6242393/250000), (18161/12500), (7753/2500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip219Hull3
#print axioms Sharp.UniformTail.Strip219Hull3.hull_noisy
