module

public import UniformTail.Multi215.Strip215Hull10Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip215Hull10
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip215Hull10.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/168), (9/35)⟩ ⟨(-1373/3125), (-879/25000)⟩ (2721/20000) (11727/12500) (39057/100000) (34373/50000) (2721/20000) (771/10000) (11361/8000),
      ⟨(138231517/5000000), (225625249546415189113233701/305941170850000000000000000), (468000000/2361480863), (13799335514729644606131805300634269623237653902000497/694789418325643170409803421679130760250000000000000), (35389031417404023411110674914195501539189406617318367659/1009758087410725800302690450857180515500000000000000000)⟩⟩,
    slabs := [⟨⟨(-1373/3125), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/168), (9/35)⟩, ⟨(241729493761131127087/603798733678400000000), (441568529/1000000000)⟩, (7275343/5000000), (18161/12500), (64451/20000)⟩,
   ⟨(3929524145/8645055482), (218664043717/140892078928), (1806513/50000000)⟩, (138231517/5000000), (145227/100000), (80323/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip215Hull10
#print axioms Sharp.UniformTail.Strip215Hull10.hull_noisy
