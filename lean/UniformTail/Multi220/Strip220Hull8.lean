module

public import UniformTail.Multi220.Strip220Hull8Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip220Hull8
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip220Hull8.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(11/42), (221/840)⟩ ⟨(-83667/100000), (-107/5000)⟩ (12989/100000) (9399/10000) (9247/25000) (3413/5000) (12989/100000) (7687/100000) (139693/96000),
      ⟨(52783197/2000000), (1883895291212538196519103309/2773976162580000000000000000), (65768750/327676671), (246440581431257038201773057844033915062043/11823770749747566911721000000000000000000), (2761789286277818090201237972613642572253019/78414422471132358317343000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(11/42), (221/840)⟩, ⟨(19521102991018732441/48805000000000000000), (441568529/1000000000)⟩, (2778063/2000000), (141043/100000), (12719/4000)⟩,
   ⟨(29573958867/61643914724), (27448892939/17612547064), (340597/10000000)⟩, (52783197/2000000), (141019/100000), (63369/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip220Hull8
#print axioms Sharp.UniformTail.Strip220Hull8.hull_noisy
