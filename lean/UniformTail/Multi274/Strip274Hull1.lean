module

public import UniformTail.Multi274.Strip274Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip274Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip274Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(137/420), (55/168)⟩ ⟨(-73997/100000), (2153/50000)⟩ (12603/100000) (93393/100000) (7243/20000) (58941/100000) (12603/100000) (302/3125) (667805993419/560000000000),
      ⟨(21853059/1250000), (649779762981394337119103309/2956322673990000000000000000), (2427734375/10702625031), (50729434379587849194213662883873871218779/2118051692002544512592700000000000000000), (84357043150288524972307508588577935117/2700820143511974667260000000000000000)⟩⟩,
    slabs := [⟨⟨(-73997/100000), (2153/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(137/420), (55/168)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (1150161/1250000), (144501/100000), (66451/25000)⟩,
   ⟨(27334509/50000000), (127342277/100000000), (731009/25000000)⟩, (21853059/1250000), (72263/50000), (264979/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip274Hull1
#print axioms Sharp.UniformTail.Strip274Hull1.hull_noisy
