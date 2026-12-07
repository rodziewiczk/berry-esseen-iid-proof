module

public import UniformTail.Multi273.Strip273Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip273Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip273Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(13/40), (137/420)⟩ ⟨(-73997/100000), (2153/50000)⟩ (127/1000) (46681/50000) (18163/50000) (59121/100000) (127/1000) (4841/50000) (836771862819/700000000000),
      ⟨(44142073/2500000), (666801598602434038219103309/2953552945770000000000000000), (1211593750/5349807603), (71078525063043113436289985480136661273/2981711372962420999250000000000000000), (526868562123019910169261023228618095651/16849153558880256095002500000000000000)⟩⟩,
    slabs := [⟨⟨(-73997/100000), (2153/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(13/40), (137/420)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (2323267/2500000), (72339/50000), (266509/100000)⟩,
   ⟨(10879193/20000000), (12762713/10000000), (368917/12500000)⟩, (44142073/2500000), (9039/6250), (265819/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip273Hull1
#print axioms Sharp.UniformTail.Strip273Hull1.hull_noisy
