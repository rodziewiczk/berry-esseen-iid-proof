module

public import UniformTail.Multi216.Strip216Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip216Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip216Hull6.txt"
private theorem count : cells.length = 10 := by decide +kernel
private def lookup (i : Fin 10) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 10) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 10 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(9/35), (31/120)⟩ ⟨(-16871/20000), (-879/25000)⟩ (571/4000) (93537/100000) (20457/50000) (69803/100000) (571/4000) (8063/100000) (11361/8000),
      ⟨(55326157/2000000), (25984944055671389622326017/35813307240000000000000000), (556250/2793681), (2942501698106781900754495390056267934219052228470802661187/152011327490359500392709059538768069078000000000000000000), (192706760794130107391458954061865861482109185276508167061589/5622656010208183836748143740849561563578000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-87871/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩]⟩,
      ⟨⟨(-87871/200000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(9/35), (31/120)⟩, ⟨(19521102991018732441/48805000000000000000), (4449664531/10000000000)⟩, (2911903/2000000), (74691/50000), (324199/100000)⟩,
   ⟨(3769184337/8645055482), (108326923545/71194632496), (377321/10000000)⟩, (55326157/2000000), (149317/100000), (322643/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip216Hull6
#print axioms Sharp.UniformTail.Strip216Hull6.hull_noisy
