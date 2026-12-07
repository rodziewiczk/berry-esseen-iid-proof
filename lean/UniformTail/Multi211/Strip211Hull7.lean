module

public import UniformTail.Multi211.Strip211Hull7Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip211Hull7
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip211Hull7.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(211/840), (53/210)⟩ ⟨(-12829/20000), (-8787/20000)⟩ (3361/25000) (23487/25000) (40551/100000) (69291/100000) (3361/25000) (7427/100000) (11361/8000),
      ⟨(282406329/10000000), (2151974273891895506419103309/2736585464130000000000000000), (8321000000/42506079147), (46189718415462239840283420628656653702889109684313/2385006736202334189795153508186500000000000000000), (4551335318364663591255093603783376670668894554671/129829753718447115116191099639500000000000000000)⟩⟩,
    slabs := [⟨⟨(-12829/20000), (-8787/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(211/840), (53/210)⟩, ⟨(241729493761131127087/598674639737600000000), (441568529/1000000000)⟩, (14863491/10000000), (148337/100000), (81641/25000)⟩,
   ⟨(3902693041/8724690215), (155274063/100000000), (3614333/100000000)⟩, (282406329/10000000), (18553/12500), (16279/5000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip211Hull7
#print axioms Sharp.UniformTail.Strip211Hull7.hull_noisy
