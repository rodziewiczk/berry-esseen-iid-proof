module

public import UniformTail.Multi261.Strip261Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip261Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip261Hull1.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(87/280), (131/420)⟩ ⟨(-19383/25000), (39/2000)⟩ (6857/50000) (18613/20000) (37907/100000) (12369/20000) (6857/50000) (9833/100000) (78815016005996883766531337409346869921681383024987701/63996264629653675964422493924869099251956775000000000),
      ⟨(49382159/2500000), (888229970964910451419103309/2918608401870000000000000000), (4732375000/21332598399), (853283528395382346192299918998254656692757/37756153854259985861760750000000000000000), (166331155370625101278119957727289697320923/5277276366785941005069093750000000000000)⟩⟩,
    slabs := [⟨⟨(-19383/25000), (39/2000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(87/280), (131/420)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (2599061/2500000), (18309/12500), (278599/100000)⟩,
   ⟨(51299199/100000000), (6567699/5000000), (1626761/50000000)⟩, (49382159/2500000), (2929/2000), (1387/500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip261Hull1
#print axioms Sharp.UniformTail.Strip261Hull1.hull_noisy
