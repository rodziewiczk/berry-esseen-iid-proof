module

public import UniformTail.Multi238.Strip238Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip238Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip238Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(17/60), (239/840)⟩ ⟨(-16351/10000), (-20601/25000)⟩ (2051/20000) (95067/100000) (4697/12500) (64037/100000) (2051/20000) (3307/50000) (751639435213825362783618968609104463279038533547643/574477360420438433220030329890123161741337500000000),
      ⟨(100779059/5000000), (1401217092688823576719103309/2842480211130000000000000000), (8977437500/42960980349), (2451104469278138587664703237190597292309/111480936571023857757150000000000000000), (108661807610448726804547638105499978839401/3187454310363214554035100000000000000000)⟩⟩,
    slabs := [⟨⟨(-16351/10000), (-20601/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(17/60), (239/840)⟩, ⟨(69820598821888108729/195220000000000000000), (4814639277/10000000000)⟩, (5304161/5000000), (144147/100000), (37159/12500)⟩,
   ⟨(25627727/50000000), (145711031/100000000), (2582811/100000000)⟩, (100779059/5000000), (144179/100000), (1483/500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip238Hull0
#print axioms Sharp.UniformTail.Strip238Hull0.hull_noisy
