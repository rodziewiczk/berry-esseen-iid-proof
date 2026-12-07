module

public import UniformTail.Multi220.Strip220Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip220Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip220Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(11/42), (221/840)⟩ ⟨(-20649/12500), (-41833/50000)⟩ (9541/100000) (11953/12500) (39291/100000) (16729/25000) (9541/100000) (5569/100000) (80414172357718713826363347892974353378725456788227/58275879548312810476170273486055932195006250000000),
      ⟨(228408253/10000000), (1883895291212538196519103309/2773976162580000000000000000), (8549937500/42986718873), (29008448182534877490629001842773809333547/1400151066197453663289000000000000000000), (107215700879290740909785783676787008638123/3020905883178654628521000000000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-41833/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(11/42), (221/840)⟩, ⟨(711859244714668009/1952200000000000000), (596849923/1250000000)⟩, (12021487/10000000), (29347/20000), (15801/5000)⟩,
   ⟨(24493493/50000000), (77704217/50000000), (2524447/100000000)⟩, (228408253/10000000), (73413/50000), (157637/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip220Hull0
#print axioms Sharp.UniformTail.Strip220Hull0.hull_noisy
