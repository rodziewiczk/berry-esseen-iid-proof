module

public import UniformTail.Multi238.Strip238Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip238Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip238Hull2.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(17/60), (239/840)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (6707/50000) (93553/100000) (9999/25000) (82/125) (6707/50000) (8753/100000) (12961/9600),
      ⟨(232325863/10000000), (1401217092688823576719103309/2842480211130000000000000000), (8977437500/42621873399), (9156931480475185522948321649697431719181866852801/420544536950363784620351394227250000000000000000), (1433120165793065172108955328422627493317865525993029/42944713835525926754681400371663250000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(17/60), (239/840)⟩, ⟨(83402281756707328692867/228886400000000000000000), (4793612291/10000000000)⟩, (12227677/10000000), (148823/100000), (299683/100000)⟩,
   ⟨(76603468475/143497785808), (17728869/12500000), (3351761/100000000)⟩, (232325863/10000000), (148883/100000), (298831/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip238Hull2
#print axioms Sharp.UniformTail.Strip238Hull2.hull_noisy
