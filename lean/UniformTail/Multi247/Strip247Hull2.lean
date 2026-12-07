module

public import UniformTail.Multi247.Strip247Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip247Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip247Hull2.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(247/840), (31/105)⟩ ⟨(-40369/50000), (-47/25000)⟩ (6171/50000) (93923/100000) (37921/100000) (63179/100000) (6171/50000) (8379/100000) (20943828708331190943229940038993213144986223139864477174551931/16408002236830109157155134622080055630757802216895055000000000),
      ⟨(6487493/312500), (107874352440406024256282119/261249382170000000000000000), (9176000000/42765026409), (1093866815788673943810342308138670375383853481126337/48716131952684365431048727892337750000000000000000), (597661854754722552459034637336441978049647804449/18070359535900616766694015154812500000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(247/840), (31/105)⟩, ⟨(28490902766075948728841/72710400000000000000000), (9614598189/20000000000)⟩, (341447/312500), (145291/100000), (144509/50000)⟩,
   ⟨(2458202128/4616660779), (69506391/50000000), (3027151/100000000)⟩, (6487493/312500), (145343/100000), (144269/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip247Hull2
#print axioms Sharp.UniformTail.Strip247Hull2.hull_noisy
