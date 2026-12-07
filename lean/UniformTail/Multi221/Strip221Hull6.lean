module

public import UniformTail.Multi221.Strip221Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip221Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip221Hull6.txt"
private theorem count : cells.length = 10 := by decide +kernel
private def lookup (i : Fin 10) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 10) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 10 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(221/840), (37/140)⟩ ⟨(-83667/100000), (-107/5000)⟩ (432/3125) (93641/100000) (20077/50000) (68621/100000) (432/3125) (4031/50000) (132971/96000),
      ⟨(131419029/5000000), (206134349367388721713233701/308666486730000000000000000), (952750000/4723259989), (245879331603355751037607065743253268071313832761891/12394506920944330428303173049544625000000000000000), (87061943682786688899391812629692489770276260810299/2559196538066534830928902975260500000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(221/840), (37/140)⟩, ⟨(23193972914551346987043/57221600000000000000000), (8968611613/20000000000)⟩, (6916791/5000000), (9243/6250), (158957/50000)⟩,
   ⟨(3920552891/8724690215), (74815903/50000000), (3606939/100000000)⟩, (131419029/5000000), (9249/6250), (79149/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip221Hull6
#print axioms Sharp.UniformTail.Strip221Hull6.hull_noisy
