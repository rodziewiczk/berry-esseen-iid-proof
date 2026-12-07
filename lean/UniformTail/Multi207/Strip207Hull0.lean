module

public import UniformTail.Multi207.Strip207Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip207Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip207Hull0.txt"
private theorem count : cells.length = 2 := by decide +kernel
private def lookup (i : Fin 2) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 2) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 2 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(69/280), (26/105)⟩ ⟨(-164751/100000), (-42177/50000)⟩ (3883/50000) (3017/3125) (9913/25000) (2721/4000) (3883/50000) (2111/50000) (463462112980137949862827220784061624327934764613331/321521083473717862585678387984763499035431250000000),
      ⟨(3015471/125000), (2276842603386054310819103309/2719264607010000000000000000), (4108000000/21576660147), (17490754313703483816145311915690596789/868392690841844932260000000000000000), (12232318705946264561035930154637544100941/330139994205879683518875000000000000000)⟩⟩,
    slabs := [⟨⟨(-164751/100000), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(69/280), (26/105)⟩, ⟨(711859244714668009/1952200000000000000), (9487800821/20000000000)⟩, (158709/125000), (73689/50000), (329327/100000)⟩,
   ⟨(1945463/4000000), (20562409/12500000), (1073333/50000000)⟩, (3015471/125000), (147349/100000), (32833/10000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip207Hull0
#print axioms Sharp.UniformTail.Strip207Hull0.hull_noisy
