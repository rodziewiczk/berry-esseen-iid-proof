module

public import UniformTail.Multi247.Strip247Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip247Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip247Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(247/840), (31/105)⟩ ⟨(-40369/50000), (-47/25000)⟩ (403/3125) (9359/10000) (7037/20000) (63579/100000) (403/3125) (2193/25000) (15361/12000),
      ⟨(53296957/2500000), (107874352440406024256282119/261249382170000000000000000), (9176000000/42706950237), (684656462274298694825103636339090662559213540067/30498502107426144691985462762027343750000000000), (15679712421546051680701890762928404069620202123763/475118142099802202068295020763250000000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(247/840), (31/105)⟩, ⟨(349800170071711796249743/843156426429440000000000), (4592314303/10000000000)⟩, (2805103/2500000), (69617/50000), (29001/10000)⟩,
   ⟨(49667329/100000000), (51705719307/36738514424), (3158843/100000000)⟩, (53296957/2500000), (69671/50000), (57841/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip247Hull3
#print axioms Sharp.UniformTail.Strip247Hull3.hull_noisy
