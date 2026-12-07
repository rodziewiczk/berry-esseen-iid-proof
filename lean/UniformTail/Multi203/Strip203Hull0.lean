module

public import UniformTail.Multi203.Strip203Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip203Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip203Hull0.txt"
private theorem count : cells.length = 2 := by decide +kernel
private def lookup (i : Fin 2) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 2) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 2 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(29/120), (17/70)⟩ ⟨(-163937/100000), (-42177/50000)⟩ (3523/50000) (48443/50000) (19683/50000) (2124/3125) (3523/50000) (3747/100000) (436565042819584941546365672497141375041913474559/298521968855928623558813217398877754759375000000),
      ⟨(1955309/80000), (267248026044468123913233701/300166620460000000000000000), (450500000/2401567371), (177407344599836843190847483067706158337/8854980706874932029400000000000000000), (10830581795402436630792973007934054243249/287468713772915843147000000000000000000)⟩⟩,
    slabs := [⟨⟨(-163937/100000), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(29/120), (17/70)⟩, ⟨(711859244714668009/1952200000000000000), (4730596173/10000000000)⟩, (102911/80000), (146661/100000), (332553/100000)⟩,
   ⟨(24345539/50000000), (83807313/50000000), (988421/50000000)⟩, (1955309/80000), (4584/3125), (331743/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip203Hull0
#print axioms Sharp.UniformTail.Strip203Hull0.hull_noisy
