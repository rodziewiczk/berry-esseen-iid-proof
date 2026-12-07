module

public import UniformTail.Multi214.Strip214Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip214Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip214Hull2.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(107/420), (43/168)⟩ ⟨(-12829/20000), (-8787/20000)⟩ (6569/50000) (1881/2000) (21539/50000) (34547/50000) (6569/50000) (3757/50000) (11361/8000),
      ⟨(276537001/10000000), (2060633880893776403119103309/2749289681250000000000000000), (4199218750/21277461051), (2472004494748315860990077799998058265335807857687/122684985956127178776376332028125000000000000000), (9581906468579495044282209396506366907728741513917/271980762686930466956055645731250000000000000000)⟩⟩,
    slabs := [⟨⟨(-12829/20000), (-8787/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(107/420), (43/168)⟩, ⟨(55044655165024084567/142211000692800000000), (2288990907/5000000000)⟩, (14554579/10000000), (19287/12500), (32379/10000)⟩,
   ⟨(17969397647/35325482320), (77036177/50000000), (1751789/50000000)⟩, (276537001/10000000), (77157/50000), (161507/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip214Hull2
#print axioms Sharp.UniformTail.Strip214Hull2.hull_noisy
