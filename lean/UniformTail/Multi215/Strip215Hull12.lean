module

public import UniformTail.Multi215.Strip215Hull12Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip215Hull12
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip215Hull12.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/168), (9/35)⟩ ⟨(-3517/100000), (77321/100000)⟩ (6103/50000) (94517/100000) (41909/100000) (34111/50000) (6103/50000) (213/3125) (381807871023309798521742625648171813822354087/273268582218476628724902059347696543750000000),
      ⟨(1632233/62500), (225625249546415189113233701/305941170850000000000000000), (936000000/4740578549), (131168919464868781787952988486894341/6699150374456189300000000000000000), (829712169145142621442162236096155873133/23662329682116811922250000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (77321/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/168), (9/35)⟩, ⟨(711859244714668009/1952200000000000000), (9521936877/20000000000)⟩, (85907/62500), (75923/50000), (64373/20000)⟩,
   ⟨(1813257/4000000), (77410713/50000000), (3253499/100000000)⟩, (1632233/62500), (37979/25000), (40089/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip215Hull12
#print axioms Sharp.UniformTail.Strip215Hull12.hull_noisy
