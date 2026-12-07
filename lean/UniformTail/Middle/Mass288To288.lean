module

public import UniformTail.Middle.Mass288To288Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass288To288
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass288To288.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(12/35), (289/840)⟩ ⟨(-144809/100000), (13817/12500)⟩ (5681/50000) (23463/25000) (17647/50000) (56013/100000) (5681/50000) (9291/100000) (388045921607/336000000000),
      ⟨(75927819/5000000), (434582605511838521719103309/2992857121800000000000000000), (4976218750/21480823791), (14201543094937587820102880476677088185301/560497388080190811978000000000000000000), (261589921381443776729381423112278867720521/8442349386670774178058000000000000000000)⟩⟩,
    slabs := [⟨⟨(-144809/100000), (-34273/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩,
      ⟨⟨(-34273/200000), (13817/12500)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(12/35), (289/840)⟩, ⟨(1071859244714668009/3050312500000000000), (4896739317/10000000000)⟩, (3996201/5000000), (4518/3125), (253413/100000)⟩,
   ⟨(914217/1562500), (123501723/100000000), (1290649/50000000)⟩, (75927819/5000000), (144563/100000), (252661/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 288 288).all
    (fun a => routesRow (massBlock 288 288) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 288 ≤ i.val) (high : i.val ≤ 288)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass288To288
#print axioms Sharp.UniformTail.Mass288To288.all_noisy_rows
