module

public import UniformTail.Multi213.Strip213Hull13Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip213Hull13
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip213Hull13.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(71/280), (107/420)⟩ ⟨(-16871/20000), (-879/25000)⟩ (13673/100000) (93831/100000) (40443/100000) (69917/100000) (13673/100000) (7647/100000) (139693/96000),
      ⟨(34981223/1250000), (2090860597214816104219103309/2745081966060000000000000000), (4186375000/21244751199), (13850306520442344706083717502297753428829053214269/711177084800140105086150551263000000000000000000), (170644129533878245454042433906170223509016032087941/4900247823015275929985682172389000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(71/280), (107/420)⟩, ⟨(19521102991018732441/48805000000000000000), (441568529/1000000000)⟩, (1841117/1250000), (29633/20000), (81641/25000)⟩,
   ⟨(27262266925/61001821468), (27336883203/17662741160), (1825961/50000000)⟩, (34981223/1250000), (37057/25000), (325383/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip213Hull13
#print axioms Sharp.UniformTail.Strip213Hull13.hull_noisy
