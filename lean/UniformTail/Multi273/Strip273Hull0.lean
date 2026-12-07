module

public import UniformTail.Multi273.Strip273Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip273Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip273Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(13/40), (137/420)⟩ ⟨(-741/500), (-18499/25000)⟩ (4617/50000) (23779/25000) (17017/50000) (2847/5000) (4617/50000) (7141/100000) (836771862819/700000000000),
      ⟨(36618263/2500000), (666801598602434038219103309/2953552945770000000000000000), (9692750000/43146010719), (4451649392755407733590844334480025459181/176648952093861310045500000000000000000), (16406077639866971267144890992313995304523/503472430052814139480500000000000000000)⟩⟩,
    slabs := [⟨⟨(-741/500), (-18499/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(13/40), (137/420)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (1927277/2500000), (28081/20000), (8222/3125)⟩,
   ⟨(58321481/100000000), (26369877/20000000), (2163241/100000000)⟩, (36618263/2500000), (1123/800), (52459/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip273Hull0
#print axioms Sharp.UniformTail.Strip273Hull0.hull_noisy
