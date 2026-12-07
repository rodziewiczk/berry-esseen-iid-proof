module

public import UniformTail.Multi256.Strip256Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip256Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip256Hull2.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(32/105), (257/840)⟩ ⟨(243/25000), (58499/50000)⟩ (323/3125) (23693/25000) (8917/25000) (30239/50000) (323/3125) (367/5000) (986309978874255393600709585868432985826690762110979/790384667506009947684334828335599354228650000000000),
      ⟨(88072543/5000000), (989845249945108956919103309/2903100713100000000000000000), (9364437500/42998489163), (15807693350120198953686696566711987084573/673648715017195643523000000000000000000), (178954207872059002377922430822835973859201/5415298341015502965459000000000000000000)⟩⟩,
    slabs := [⟨⟨(243/25000), (58499/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(32/105), (257/840)⟩, ⟨(69820598821888108729/195220000000000000000), (9689869391/20000000000)⟩, (4635397/5000000), (28333/20000), (279369/100000)⟩,
   ⟨(54163431/100000000), (17188623/12500000), (2497757/100000000)⟩, (88072543/5000000), (70867/50000), (139157/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip256Hull2
#print axioms Sharp.UniformTail.Strip256Hull2.hull_noisy
