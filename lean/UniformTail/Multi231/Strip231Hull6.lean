module

public import UniformTail.Multi231.Strip231Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip231Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip231Hull6.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(11/40), (29/105)⟩ ⟨(-981/50000), (128449/100000)⟩ (11487/100000) (94599/100000) (19643/50000) (16441/25000) (11487/100000) (7079/100000) (70675838233470373983701330411575189034709238267381/53012899149244572499523779715353613489775000000000),
      ⟨(111962573/5000000), (1580452149221101484419103309/2816806703130000000000000000), (8816000000/42805465227), (706838667817569131035914911800673449877/33602888708094412809900000000000000000), (56394018349877922454641745439753616986609/1652051428431947064616500000000000000000)⟩⟩,
    slabs := [⟨⟨(-981/50000), (128449/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(11/40), (29/105)⟩, ⟨(69820598821888108729/195220000000000000000), (9595314011/20000000000)⟩, (5892767/5000000), (147063/100000), (61021/20000)⟩,
   ⟨(1950499/4000000), (147576687/100000000), (2935453/100000000)⟩, (111962573/5000000), (73581/50000), (152201/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip231Hull6
#print axioms Sharp.UniformTail.Strip231Hull6.hull_noisy
