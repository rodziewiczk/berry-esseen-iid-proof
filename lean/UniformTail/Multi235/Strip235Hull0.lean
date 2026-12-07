module

public import UniformTail.Multi235.Strip235Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip235Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip235Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(47/168), (59/210)⟩ ⟨(-16351/10000), (-20601/25000)⟩ (322/3125) (19017/20000) (1186/3125) (32327/50000) (322/3125) (327/5000) (102168355604590000456417225012506922125271870354880003/77437889604170664130007926302542319239289675000000000),
      ⟨(51746519/2500000), (1476711628846942680019103309/2831624975340000000000000000), (8909000000/42947094141), (4998817053070312017335482474306668497/230120602322180215800000000000000000), (27808811518990684261400608659493691478869/812503845177351212697000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16351/10000), (-20601/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(47/168), (59/210)⟩, ⟨(69820598821888108729/195220000000000000000), (9595314011/20000000000)⟩, (2723501/2500000), (7237/5000), (300857/100000)⟩,
   ⟨(12675079/25000000), (147070049/100000000), (2614299/100000000)⟩, (51746519/2500000), (579/400), (299827/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip235Hull0
#print axioms Sharp.UniformTail.Strip235Hull0.hull_noisy
