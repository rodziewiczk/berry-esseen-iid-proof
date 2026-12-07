module

public import UniformTail.Multi213.Strip213Hull14Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip213Hull14
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip213Hull14.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(71/280), (107/420)⟩ ⟨(-3517/100000), (77321/100000)⟩ (767/6250) (2363/2500) (21177/50000) (68609/100000) (767/6250) (6767/100000) (22097356462780947902914658325990181775005195494971/15718662386389468416323995774789184523841406250000),
      ⟨(132997131/5000000), (2090860597214816104219103309/2745081966060000000000000000), (523296875/2665568934), (6706629284859506524298238197243385396839/345685378819283967849000000000000000000), (95978835314356980444824623745897563526909/2727660452649107797563000000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (77321/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(71/280), (107/420)⟩, ⟨(711859244714668009/1952200000000000000), (9521936877/20000000000)⟩, (6999849/5000000), (152759/100000), (324209/100000)⟩,
   ⟨(22465713/50000000), (38952361/25000000), (102813/3125000)⟩, (132997131/5000000), (7641/5000), (161521/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip213Hull14
#print axioms Sharp.UniformTail.Strip213Hull14.hull_noisy
