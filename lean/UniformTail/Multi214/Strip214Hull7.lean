module

public import UniformTail.Multi214.Strip214Hull7Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip214Hull7
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip214Hull7.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(107/420), (43/168)⟩ ⟨(-12829/20000), (-8787/20000)⟩ (13373/100000) (11743/12500) (9917/25000) (69147/100000) (13373/100000) (1891/25000) (11361/8000),
      ⟨(277315127/10000000), (2060633880893776403119103309/2749289681250000000000000000), (8398437500/42528320541), (71086724515001059848848869155584485273760183868960725640403/3568059151937566684378201314234408873768750000000000000000), (889175102550359905392965884731905739737689670758256485769/25245200882729658020078572756272212364843750000000000000)⟩⟩,
    slabs := [⟨⟨(-12829/20000), (-8787/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(107/420), (43/168)⟩, ⟨(241729493761131127087/593550545796800000000), (441568529/1000000000)⟩, (14595533/10000000), (146467/100000), (324199/100000)⟩,
   ⟨(4053427872/8724690215), (220062411925/140892078928), (3563899/100000000)⟩, (277315127/10000000), (146593/100000), (40379/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip214Hull7
#print axioms Sharp.UniformTail.Strip214Hull7.hull_noisy
