module

public import UniformTail.Middle.Mass282To282Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass282To282
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass282To282.txt"
private theorem count : cells.length = 16 := by decide +kernel
private def lookup (i : Fin 16) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 16) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 16 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(47/140), (283/840)⟩ ⟨(-591/400), (113663/100000)⟩ (2401/20000) (93607/100000) (1801/5000) (28763/50000) (2401/20000) (1909/20000) (98315052893/84000000000),
      ⟨(162083661/10000000), (521528006433076728319103309/2977707801600000000000000000), (2462984375/10721756934), (759369344971841917971264749106548297839/30809300927664689203200000000000000000), (351072756901594952038787078208476149720453/11323931461630835212032000000000000000000)⟩⟩,
    slabs := [⟨⟨(-591/400), (-329587/400000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨13, by decide⟩]⟩,
      ⟨⟨(-329587/400000), (-34087/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨14, by decide⟩]⟩,
      ⟨⟨(-34087/200000), (113663/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨15, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(47/140), (283/840)⟩, ⟨(1071859244714668009/3050312500000000000), (4892295639/10000000000)⟩, (8530719/10000000), (72601/50000), (25929/10000)⟩,
   ⟨(1418921/2500000), (62500571/50000000), (343813/12500000)⟩, (162083661/10000000), (36299/25000), (258373/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 282 282).all
    (fun a => routesRow (massBlock 282 282) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 282 ≤ i.val) (high : i.val ≤ 282)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass282To282
#print axioms Sharp.UniformTail.Mass282To282.all_noisy_rows
