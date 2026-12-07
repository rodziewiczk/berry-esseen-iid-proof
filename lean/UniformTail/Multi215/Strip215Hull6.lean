module

public import UniformTail.Multi215.Strip215Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip215Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip215Hull6.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/168), (9/35)⟩ ⟨(-16871/20000), (-8787/20000)⟩ (1673/12500) (93931/100000) (2467/6250) (4337/6250) (1673/12500) (7623/100000) (11361/8000),
      ⟨(17212271/625000), (225625249546415189113233701/305941170850000000000000000), (62400000/315049273), (184218326393286699589618503579697202560494056588635748539/9201777809590596283122663322563949285281250000000000000), (1149696389598054317659976002290770650729911658181037236967/32706308005824674867879778144947474109500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-8787/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/168), (9/35)⟩, ⟨(241729493761131127087/593550545796800000000), (441568529/1000000000)⟩, (905909/625000), (1461/1000), (324199/100000)⟩,
   ⟨(4024246593/8645055482), (220062411925/140892078928), (711269/20000000)⟩, (17212271/625000), (36551/25000), (161419/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip215Hull6
#print axioms Sharp.UniformTail.Strip215Hull6.hull_noisy
