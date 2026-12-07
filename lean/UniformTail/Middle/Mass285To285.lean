module

public import UniformTail.Middle.Mass285To285Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass285To285
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass285To285.txt"
private theorem count : cells.length = 10 := by decide +kernel
private def lookup (i : Fin 10) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 10) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 10 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(19/56), (143/420)⟩ ⟨(-73011/50000), (112017/100000)⟩ (11669/100000) (18747/20000) (17817/50000) (56757/100000) (11669/100000) (9403/100000) (2441350067369/2100000000000),
      ⟨(156809033/10000000), (477064939919957625019103309/2985376860900000000000000000), (2475687500/10731497301), (17057673712096573420879907196768300760181/682336428160142942529000000000000000000), (87324731847689371855135976253224811372721/2814697153771140246609000000000000000000)⟩⟩,
    slabs := [⟨⟨(-73011/50000), (-6801/40000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩]⟩,
      ⟨⟨(-6801/40000), (112017/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(19/56), (143/420)⟩, ⟨(1071859244714668009/3050312500000000000), (4896739317/10000000000)⟩, (8253107/10000000), (144827/100000), (255991/100000)⟩,
   ⟨(7205763/12500000), (124259869/100000000), (665539/25000000)⟩, (156809033/10000000), (36207/25000), (6387/2500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 285 285).all
    (fun a => routesRow (massBlock 285 285) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 285 ≤ i.val) (high : i.val ≤ 285)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass285To285
#print axioms Sharp.UniformTail.Mass285To285.all_noisy_rows
