module

public import UniformTail.Multi235.Strip235Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip235Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip235Hull3.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(47/168), (59/210)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (12983/100000) (18763/20000) (39831/100000) (1641/2500) (12983/100000) (1651/20000) (1270052738497774569251683701087302636591419486996678618135321/963775860398528779614742616166209464270434791172975000000000),
      ⟨(29022481/1250000), (1476711628846942680019103309/2831624975340000000000000000), (8909000000/42657238071), (4283448268437905687176633849627597618979710182991/200053495674630855011489623673400000000000000000), (451804055150926140330721528353593872822217884577/13416463679461038234550659298200000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(47/168), (59/210)⟩, ⟨(86075734316437531965363/223508800000000000000000), (9521936877/20000000000)⟩, (1527499/1250000), (927/625), (30097/10000)⟩,
   ⟨(930696707/1811551122), (143790151/100000000), (3271569/100000000)⟩, (29022481/1250000), (37093/25000), (30097/10000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip235Hull3
#print axioms Sharp.UniformTail.Strip235Hull3.hull_noisy
