module

public import UniformTail.Multi215.Strip215Hull9Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip215Hull9
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip215Hull9.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/168), (9/35)⟩ ⟨(-12829/20000), (-8787/20000)⟩ (13323/100000) (11743/12500) (39171/100000) (4309/6250) (13323/100000) (7563/100000) (11361/8000),
      ⟨(273727547/10000000), (225625249546415189113233701/305941170850000000000000000), (187200000/945300797), (5757358765831765881520888684565568857771421200549172851/289896337625811008066227784027011378937500000000000000), (4553921927403897823009107594944232504746115791171407749483/130156049606705489075014868594667408924500000000000000000)⟩⟩,
    slabs := [⟨⟨(-12829/20000), (-8787/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/168), (9/35)⟩, ⟨(241729493761131127087/603798733678400000000), (441568529/1000000000)⟩, (14406713/10000000), (145431/100000), (20213/6250)⟩,
   ⟨(3929524145/8645055482), (218664043717/140892078928), (708147/20000000)⟩, (273727547/10000000), (145539/100000), (160929/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip215Hull9
#print axioms Sharp.UniformTail.Strip215Hull9.hull_noisy
