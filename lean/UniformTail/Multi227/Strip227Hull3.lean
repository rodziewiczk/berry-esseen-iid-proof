module

public import UniformTail.Multi227.Strip227Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip227Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip227Hull3.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(227/840), (19/70)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (3027/25000) (47173/50000) (39979/100000) (3283/5000) (3027/25000) (917/12500) (89784699309960827338765532548826725597700510703340263458571/66572877180391941818405547031731938763617304173916250000000),
      ⟨(119259523/5000000), (62507924856120751437744567/103762549450000000000000000), (969000000/4747028713), (53258301744313553454724437625385551010893843339133/2546366599438473453893071377999750000000000000000), (249791405772979207620519107163900439389158350813/7235218005708821534493762811500000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(227/840), (19/70)⟩, ⟨(1850333350915849485027/4763300263040000000000), (9487800821/20000000000)⟩, (6276817/5000000), (148291/100000), (307119/100000)⟩,
   ⟨(2262301796/4528877805), (5949063/4000000), (3121863/100000000)⟩, (119259523/5000000), (148299/100000), (153293/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip227Hull3
#print axioms Sharp.UniformTail.Strip227Hull3.hull_noisy
