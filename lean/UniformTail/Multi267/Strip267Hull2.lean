module

public import UniformTail.Multi267.Strip267Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip267Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip267Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(89/280), (67/210)⟩ ⟨(2709/100000), (56269/50000)⟩ (4937/50000) (47427/50000) (17289/50000) (7281/12500) (4937/50000) (1853/25000) (84924880763/70000000000),
      ⟨(79445707/5000000), (773554320573672244819103309/2936477481840000000000000000), (1197625000/5383731087), (419282683614620357657907274808324893132229/17097592364999602150044000000000000000000), (190047770422730404148488544849745400722851/5817907473386409071076000000000000000000)⟩⟩,
    slabs := [⟨⟨(2709/100000), (56269/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(89/280), (67/210)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (4181353/5000000), (70311/50000), (10743/4000)⟩,
   ⟨(56540103/100000000), (33364299/25000000), (291993/12500000)⟩, (79445707/5000000), (4397/3125), (133937/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip267Hull2
#print axioms Sharp.UniformTail.Strip267Hull2.hull_noisy
