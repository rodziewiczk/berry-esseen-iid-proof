module

public import UniformTail.Multi202.Strip202Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip202Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip202Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(101/420), (29/120)⟩ ⟨(-16871/20000), (-879/25000)⟩ (12393/100000) (47281/50000) (41297/100000) (67387/100000) (12393/100000) (799/12500) (894609219137077383561069128020647545613346813532316853/614235544094944538315021331207603204584278408950000000),
      ⟨(18409879/625000), (348268549359464688045586187/385283986200000000000000000), (82468750/434534787), (4094903627299630255433475541384021363895189393/217720812557364677087504686800000000000000000), (6528348495065464177907039379406774400666468366561/179021179370363944503454208466000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(101/420), (29/120)⟩, ⟨(711859244714668009/1952200000000000000), (4730596173/10000000000)⟩, (968941/625000), (149961/100000), (329753/100000)⟩,
   ⟨(3769184337/8645055482), (16156853/10000000), (1718357/50000000)⟩, (18409879/625000), (29999/20000), (164377/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip202Hull1
#print axioms Sharp.UniformTail.Strip202Hull1.hull_noisy
