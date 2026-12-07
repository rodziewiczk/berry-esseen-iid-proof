module

public import UniformTail.Multi246.Strip246Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip246Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip246Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(41/140), (247/840)⟩ ⟨(-40369/50000), (-47/25000)⟩ (12939/100000) (117/125) (35363/100000) (63781/100000) (12939/100000) (1749/20000) (15361/12000),
      ⟨(215039701/10000000), (1209581908780505967919103309/2870364741930000000000000000), (366177500/1707972273), (27342910610961110140483740394479268805134470841049/1222519146577040492706746102132250000000000000000), (551808348984050160778052690879570012528103927565279/16674980120467862931706758510220500000000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(41/140), (247/840)⟩, ⟨(349800170071711796249743/852141135938560000000000), (1147195673/2500000000)⟩, (11317879/10000000), (8721/6250), (291349/100000)⟩,
   ⟨(49485853/100000000), (207168585607/146316270960), (127047/4000000)⟩, (215039701/10000000), (139621/100000), (72553/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip246Hull3
#print axioms Sharp.UniformTail.Strip246Hull3.hull_noisy
