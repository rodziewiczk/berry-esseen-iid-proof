module

public import UniformTail.Middle.Mass294To296Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass294To296
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass294To296.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(7/20), (99/280)⟩ ⟨(-35583/25000), (10963/10000)⟩ (5637/50000) (93843/100000) (8907/25000) (346/625) (5637/50000) (9493/100000) (198721638779/175000000000),
      ⟨(72165591/5000000), (36775551067057879213233701/334654672800000000000000000), (1119937500/4776017701), (1365807903317836477488690457905630587059/53187428435055387928000000000000000000), (4300527114285745392910925968999719813149/141018944960959838696000000000000000000)⟩⟩,
    slabs := [⟨⟨(-35583/25000), (10963/10000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(7/20), (99/280)⟩, ⟨(1071859244714668009/3050312500000000000), (2456470581/5000000000)⟩, (3798189/5000000), (145799/100000), (7763/3125)⟩,
   ⟨(5970149/10000000), (12074827/10000000), (2530251/100000000)⟩, (72165591/5000000), (145851/100000), (123907/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 294 296).all
    (fun a => routesRow (massBlock 294 296) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 294 ≤ i.val) (high : i.val ≤ 296)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass294To296
#print axioms Sharp.UniformTail.Mass294To296.all_noisy_rows
