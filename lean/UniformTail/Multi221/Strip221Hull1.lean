module

public import UniformTail.Multi221.Strip221Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip221Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip221Hull1.txt"
private theorem count : cells.length = 2 := by decide +kernel
private def lookup (i : Fin 2) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 2) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 2 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(221/840), (37/140)⟩ ⟨(-83667/100000), (-107/5000)⟩ (4921/50000) (95337/100000) (7109/20000) (62067/100000) (4921/50000) (5851/100000) (27562962657379688587891287555832750918154553417321439318744361/20033231737185483554602809420284914986165153282643650000000000),
      ⟨(233237407/10000000), (206134349367388721713233701/308666486730000000000000000), (952750000/4772854947), (272590569152972167660800457529465343203421/12636458564082128962749500000000000000000), (1921295023485048902815081636450488744187/52950422595998140563350000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(221/840), (37/140)⟩, ⟨(28490902766075948728841/72710400000000000000000), (2389220807/5000000000)⟩, (12275653/10000000), (4323/3125), (303759/100000)⟩,
   ⟨(752544589/1469840413), (154217051/100000000), (2594797/100000000)⟩, (233237407/10000000), (69221/50000), (60717/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip221Hull1
#print axioms Sharp.UniformTail.Strip221Hull1.hull_noisy
