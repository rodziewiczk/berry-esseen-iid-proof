module

public import UniformTail.Multi215.Strip215Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip215Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip215Hull5.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/168), (9/35)⟩ ⟨(-16871/20000), (-879/25000)⟩ (2843/25000) (94697/100000) (8947/25000) (32277/50000) (2843/25000) (6529/100000) (1258983469932906883736212045320198619897922162353237941/899982819474323873107332854073497174406227499500000000),
      ⟨(258859439/10000000), (225625249546415189113233701/305941170850000000000000000), (78000000/395928281), (1799965638948647746214665708146994348812454999/87500464989786280765512280150000000000000000), (61272739138866879875101596789381128325374192887/1710009472513289727866583615300000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/168), (9/35)⟩, ⟨(1239025825575897012889/2908416000000000000000), (4444136143/10000000000)⟩, (13624181/10000000), (69099/50000), (19631/6250)⟩,
   ⟨(4193571851/8888272286), (77700417/50000000), (759493/25000000)⟩, (258859439/10000000), (17287/12500), (78201/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip215Hull5
#print axioms Sharp.UniformTail.Strip215Hull5.hull_noisy
