module

public import UniformTail.Multi243.Strip243Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip243Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip243Hull4.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(81/280), (61/210)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (6603/50000) (46753/50000) (8931/25000) (64553/100000) (6603/50000) (8791/100000) (247228704209683061063358165402929716198899929085566981982713/191914270224748711993969368397721335859023826754678515625000),
      ⟨(221268737/10000000), (1279794492658625071219103309/2860087411440000000000000000), (4544500000/21330688869), (163766843925118900901520527699388873266366998830659/7449911544702369529189588593828000000000000000000), (17177103658586433557166003325959501911726742178657/520168264972483036404817543116000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(81/280), (61/210)⟩, ⟨(7570696161468772625729/18177600000000000000000), (1828953387/4000000000)⟩, (11645723/10000000), (140043/100000), (58913/20000)⟩,
   ⟨(48663987/100000000), (207168585607/146316270960), (1631091/50000000)⟩, (221268737/10000000), (140069/100000), (73393/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip243Hull4
#print axioms Sharp.UniformTail.Strip243Hull4.hull_noisy
