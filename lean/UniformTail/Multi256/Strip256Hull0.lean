module

public import UniformTail.Multi256.Strip256Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip256Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip256Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(32/105), (257/840)⟩ ⟨(-7779/5000), (-15799/20000)⟩ (1911/20000) (2379/2500) (17649/50000) (30087/50000) (1911/20000) (1701/25000) (7908268661115279662131063759614511083999739065866107/6335941838804046614411586360296067464045700000000000),
      ⟨(84537023/5000000), (989845249945108956919103309/2903100713100000000000000000), (4682218750/21539874573), (14080953628441677405097904702670028268209/593479144747300062993000000000000000000), (6154812117647072883377585469450285533929/184697497600999621009800000000000000000)⟩⟩,
    slabs := [⟨⟨(-7779/5000), (-15799/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(32/105), (257/840)⟩, ⟨(69820598821888108729/195220000000000000000), (9689869391/20000000000)⟩, (4449317/5000000), (141049/100000), (278827/100000)⟩,
   ⟨(6880893/12500000), (69235707/50000000), (1156747/50000000)⟩, (84537023/5000000), (70537/50000), (138963/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip256Hull0
#print axioms Sharp.UniformTail.Strip256Hull0.hull_noisy
