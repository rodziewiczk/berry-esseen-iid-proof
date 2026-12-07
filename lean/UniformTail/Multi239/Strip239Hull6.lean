module

public import UniformTail.Multi239.Strip239Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip239Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip239Hull6.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(239/840), (2/7)⟩ ⟨(-13/1000), (62287/50000)⟩ (5553/50000) (23663/25000) (18977/50000) (31989/50000) (5553/50000) (287/4000) (744448767193909043409313900702287432718401920081/570872927308985540504160429432577780561000000000),
      ⟨(207281811/10000000), (152943601110309319513233701/316227766050000000000000000), (500000000/2381783327), (570872927308985540504160429432577780561/26173131851486185965262500000000000000), (27805781063434050735438918786819626873/823591099566647196750000000000000000)⟩⟩,
    slabs := [⟨⟨(-13/1000), (62287/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(239/840), (2/7)⟩, ⟨(69820598821888108729/195220000000000000000), (4814639277/10000000000)⟩, (10909569/10000000), (72403/50000), (37067/12500)⟩,
   ⟨(50491147/100000000), (144211261/100000000), (1392177/50000000)⟩, (207281811/10000000), (28987/20000), (295531/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip239Hull6
#print axioms Sharp.UniformTail.Strip239Hull6.hull_noisy
