module

public import UniformTail.Multi206.Strip206Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip206Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip206Hull0.txt"
private theorem count : cells.length = 2 := by decide +kernel
private def lookup (i : Fin 2) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 2) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 2 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(103/420), (69/280)⟩ ⟨(-164603/100000), (-42177/50000)⟩ (7629/100000) (96613/100000) (7939/20000) (8511/12500) (7629/100000) (2061/50000) (15823666806017792075949641084508256449696029918611/10938926217824122591684975990032433029593750000000),
      ⟨(121181449/5000000), (256512209902454890213233701/301651703150000000000000000), (303312500/1598767443), (3977792956578804389563742454735236091597/197963716683768919971500000000000000000), (5068204017199268837366568569377425379881/136263596074617164924312500000000000000)⟩⟩,
    slabs := [⟨⟨(-164603/100000), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(103/420), (69/280)⟩, ⟨(711859244714668009/1952200000000000000), (9487800821/20000000000)⟩, (6377971/5000000), (73743/50000), (82533/25000)⟩,
   ⟨(48608827/100000000), (165223641/100000000), (2116279/100000000)⟩, (121181449/5000000), (147437/100000), (329331/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip206Hull0
#print axioms Sharp.UniformTail.Strip206Hull0.hull_noisy
