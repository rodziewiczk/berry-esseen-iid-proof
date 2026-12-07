module

public import UniformTail.Multi279.Strip279Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip279Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip279Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(93/280), (1/3)⟩ ⟨(597/10000), (53909/50000)⟩ (1861/20000) (23749/25000) (33569/100000) (1743/3125) (1861/20000) (3699/50000) (11785113019/10000000000),
      ⟨(70805989/5000000), (81138829293027975945586187/424264068720000000000000000), (100000000/440297361), (119434314908280248435007064999949369155193/4647653490598493061588000000000000000000), (2686570275828845774947882738928187887747/83121515448473795964000000000000000000)⟩⟩,
    slabs := [⟨⟨(597/10000), (53909/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(93/280), (1/3)⟩, ⟨(1071859244714668009/3050312500000000000), (4892295639/10000000000)⟩, (3726631/5000000), (70027/50000), (1609/625)⟩,
   ⟨(473987/800000), (25875971/20000000), (1078071/50000000)⟩, (70805989/5000000), (140133/100000), (256923/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip279Hull2
#print axioms Sharp.UniformTail.Strip279Hull2.hull_noisy
