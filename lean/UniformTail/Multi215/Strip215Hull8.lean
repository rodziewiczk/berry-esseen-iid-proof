module

public import UniformTail.Multi215.Strip215Hull8Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip215Hull8
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip215Hull8.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/168), (9/35)⟩ ⟨(-16871/20000), (-4009/6250)⟩ (689/6250) (2967/3125) (18923/50000) (67563/100000) (689/6250) (6301/100000) (11361/8000),
      ⟨(63385843/2500000), (225625249546415189113233701/305941170850000000000000000), (9360000/47555627), (395794667546828369008632609626877967567/19543764000247818694125000000000000000), (2498063412586723467491234588299824840559/70502376235457895970500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-4009/6250)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/168), (9/35)⟩, ⟨(241729493761131127087/603798733678400000000), (441568529/1000000000)⟩, (3336097/2500000), (28591/20000), (321073/100000)⟩,
   ⟨(42896444917/91782351255), (39007543/25000000), (29477/1000000)⟩, (63385843/2500000), (142999/100000), (319733/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip215Hull8
#print axioms Sharp.UniformTail.Strip215Hull8.hull_noisy
