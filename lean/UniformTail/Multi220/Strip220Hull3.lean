module

public import UniformTail.Multi220.Strip220Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip220Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip220Hull3.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(11/42), (221/840)⟩ ⟨(-5363/12500), (-107/5000)⟩ (339/2500) (18753/20000) (42309/100000) (8503/12500) (339/2500) (8019/100000) (132971/96000),
      ⟨(133661941/5000000), (1883895291212538196519103309/2773976162580000000000000000), (2137484375/10633573251), (122233845833926045133794521285448596399802539196513/5962518904470493117590460133007000000000000000000), (91954223849259035948411966248499016995436470383097/2652329598198384592083694019061000000000000000000)⟩⟩,
    slabs := [⟨⟨(-5363/12500), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(11/42), (221/840)⟩, ⟨(65005976302514588983341/165802660062080000000000), (9204180593/20000000000)⟩, (7034839/5000000), (38179/25000), (317209/100000)⟩,
   ⟨(18118161811/35325482320), (150434617/100000000), (887589/25000000)⟩, (133661941/5000000), (152781/100000), (316083/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip220Hull3
#print axioms Sharp.UniformTail.Strip220Hull3.hull_noisy
