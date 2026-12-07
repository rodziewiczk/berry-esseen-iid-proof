module

public import UniformTail.Middle.Mass287To287Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass287To287
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass287To287.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(41/120), (12/35)⟩ ⟨(-146019/100000), (22201/20000)⟩ (573/5000) (11727/12500) (35413/100000) (56239/100000) (573/5000) (233/2500) (101274598903/87500000000),
      ⟨(38362007/2500000), (4530538407099780028475791/30205904960000000000000000), (1104000000/4772248229), (46618583199243080549039115836858408713/1848189575273495484800000000000000000), (78587867457884179100759931331689105009/2533626559506897008000000000000000000)⟩⟩,
    slabs := [⟨⟨(-146019/100000), (-17507/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩,
      ⟨⟨(-17507/100000), (22201/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(41/120), (12/35)⟩, ⟨(1071859244714668009/3050312500000000000), (4896739317/10000000000)⟩, (2019053/2500000), (72337/50000), (254057/100000)⟩,
   ⟨(58227659/100000000), (4950371/4000000), (2607179/100000000)⟩, (38362007/2500000), (72331/50000), (253553/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 287 287).all
    (fun a => routesRow (massBlock 287 287) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 287 ≤ i.val) (high : i.val ≤ 287)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass287To287
#print axioms Sharp.UniformTail.Mass287To287.all_noisy_rows
