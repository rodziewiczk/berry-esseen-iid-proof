module

public import UniformTail.Multi219.Strip219Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip219Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip219Hull1.txt"
private theorem count : cells.length = 2 := by decide +kernel
private def lookup (i : Fin 2) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 2) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 2 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(73/280), (11/42)⟩ ⟨(-83667/100000), (-107/5000)⟩ (467/5000) (47783/50000) (3479/10000) (12271/20000) (467/5000) (5513/100000) (683559503993747552782869528238346416746502331155022700508603/493516933702964203799830025077172102604927802635933750000000),
      ⟨(116721503/5000000), (1912801519463577897619103309/2769927797070000000000000000), (4262500000/21503221299), (89797479504484042386683355729299865505423/4138227285745908552860250000000000000000), (6779223581696329565843352144749850700949/184390897771886733600750000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(73/280), (11/42)⟩, ⟨(28490902766075948728841/72710400000000000000000), (596849923/1250000000)⟩, (6143237/5000000), (136591/100000), (303759/100000)⟩,
   ⟨(1513009265/2931140526), (155807473/100000000), (1239861/50000000)⟩, (116721503/5000000), (136697/100000), (60717/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip219Hull1
#print axioms Sharp.UniformTail.Strip219Hull1.hull_noisy
