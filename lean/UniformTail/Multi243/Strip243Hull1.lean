module

public import UniformTail.Multi243.Strip243Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip243Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip243Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(81/280), (61/210)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (5521/50000) (18919/20000) (37121/100000) (7847/12500) (5521/50000) (147/2000) (1519237865534392309468610669351304268584141860636850588089599/1177195390653694706292258974684495429716290013243162500000000),
      ⟨(202116129/10000000), (1279794492658625071219103309/2860087411440000000000000000), (9089000000/42890677893), (1714866075771490660554714039640730260508821/76302694677612978767388000000000000000000), (103351330226145859421162586030744159003383/3061080696320901744756000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(81/280), (61/210)⟩, ⟨(207323360697569219403/518440000000000000000), (9642064131/20000000000)⟩, (10637691/10000000), (35839/25000), (145493/50000)⟩,
   ⟨(19415351/36611462), (71187971/50000000), (2742227/100000000)⟩, (202116129/10000000), (143479/100000), (581/200)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip243Hull1
#print axioms Sharp.UniformTail.Strip243Hull1.hull_noisy
