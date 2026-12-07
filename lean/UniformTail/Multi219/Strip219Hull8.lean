module

public import UniformTail.Multi219.Strip219Hull8Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip219Hull8
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip219Hull8.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(73/280), (11/42)⟩ ⟨(-83667/100000), (-107/5000)⟩ (131/1000) (23491/25000) (37509/100000) (34281/50000) (131/1000) (7691/100000) (139693/96000),
      ⟨(266177897/10000000), (1912801519463577897619103309/2769927797070000000000000000), (1364000/6813009), (11466662431054672542187939903972550005159/555878895409108992766500000000000000000), (12535347208239870713829820050942755426459/356763237183470444874750000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(73/280), (11/42)⟩, ⟨(19521102991018732441/48805000000000000000), (441568529/1000000000)⟩, (14009363/10000000), (142117/100000), (319517/100000)⟩,
   ⟨(4177354799/8793421578), (9125235895/5862281052), (551/16000)⟩, (266177897/10000000), (142097/100000), (79547/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip219Hull8
#print axioms Sharp.UniformTail.Strip219Hull8.hull_noisy
