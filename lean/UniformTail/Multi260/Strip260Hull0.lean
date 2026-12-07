module

public import UniformTail.Multi260.Strip260Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip260Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip260Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(13/42), (87/280)⟩ ⟨(-77109/50000), (-77531/100000)⟩ (2403/25000) (95083/100000) (17533/50000) (59553/100000) (2403/25000) (6981/100000) (98820295243/80000000000),
      ⟨(164503121/10000000), (100901429341216683613233701/323950227720000000000000000), (262359375/1196732047), (485160177722866892395131845264076256161/20196300835589846618000000000000000000), (1219931669412174953324867440049272907/36878173644852994160000000000000000)⟩⟩,
    slabs := [⟨⟨(-77109/50000), (-77531/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(13/42), (87/280)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (8658059/10000000), (140989/100000), (275283/100000)⟩,
   ⟨(27832827/50000000), (136703373/100000000), (576897/25000000)⟩, (164503121/10000000), (140997/100000), (274403/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip260Hull0
#print axioms Sharp.UniformTail.Strip260Hull0.hull_noisy
