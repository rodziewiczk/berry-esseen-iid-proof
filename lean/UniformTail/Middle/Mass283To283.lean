module

public import UniformTail.Middle.Mass283To283Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass283To283
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass283To283.txt"
private theorem count : cells.length = 13 := by decide +kernel
private def lookup (i : Fin 13) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 13) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 13 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(283/840), (71/210)⟩ ⟨(-147177/100000), (14143/12500)⟩ (5949/50000) (93647/100000) (7189/20000) (14321/25000) (5949/50000) (4753/50000) (87582700709/75000000000),
      ⟨(80176789/5000000), (506486902917037027219103309/2980285221690000000000000000), (1233625000/5362450191), (2561524401967049120362325788135979822451979/103445661411770271175060500000000000000000), (652501084695456524765855033772619777601/21051905831922587495015625000000000000)⟩⟩,
    slabs := [⟨⟨(-147177/100000), (-328387/400000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩]⟩,
      ⟨⟨(-328387/400000), (-34033/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨11, by decide⟩]⟩,
      ⟨⟨(-34033/200000), (14143/12500)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨12, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(283/840), (71/210)⟩, ⟨(1071859244714668009/3050312500000000000), (4896739317/10000000000)⟩, (4219831/5000000), (72541/50000), (32293/12500)⟩,
   ⟨(57047443/100000000), (62373323/50000000), (340249/12500000)⟩, (80176789/5000000), (4537/3125), (257433/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 283 283).all
    (fun a => routesRow (massBlock 283 283) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 283 ≤ i.val) (high : i.val ≤ 283)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass283To283
#print axioms Sharp.UniformTail.Mass283To283.all_noisy_rows
