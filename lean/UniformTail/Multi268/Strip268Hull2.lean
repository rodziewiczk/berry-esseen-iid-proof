module

public import UniformTail.Multi268.Strip268Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip268Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip268Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(67/210), (269/840)⟩ ⟨(2709/100000), (1121/1000)⟩ (307/3125) (47433/50000) (4307/12500) (11607/20000) (307/3125) (7407/100000) (242034917953/200000000000),
      ⟨(39340659/2500000), (755211996882632543719103309/2939378123430000000000000000), (959993750/4307684031), (628551442282118458137395404575786422416327/25526126159140228361990250000000000000000), (2654479967078165897902919236466881928592779/81277908513456724254223500000000000000000)⟩⟩,
    slabs := [⟨⟨(2709/100000), (1121/1000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(67/210), (269/840)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (2070561/2500000), (5621/4000), (133673/50000)⟩,
   ⟨(28382473/50000000), (66554169/50000000), (232009/10000000)⟩, (39340659/2500000), (14057/10000), (266929/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip268Hull2
#print axioms Sharp.UniformTail.Strip268Hull2.hull_noisy
