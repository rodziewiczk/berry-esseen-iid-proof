module

public import UniformTail.Middle.Mass284To284Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Mass284To284
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Mass284To284.txt"
private theorem count : cells.length = 12 := by decide +kernel
private def lookup (i : Fin 12) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 12) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 12 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(71/210), (19/56)⟩ ⟨(-73011/50000), (28141/25000)⟩ (589/5000) (23423/25000) (3579/10000) (57053/100000) (589/5000) (9453/100000) (46605846979/40000000000),
      ⟨(79280977/5000000), (171252483715080921671579/1038955610000000000000000), (549218750/2384063101), (922169715701709713535236292595563899/37058649065338077100000000000000000), (26127485968043901564000036959577459357/842562726673383600500000000000000000)⟩⟩,
    slabs := [⟨⟨(-73011/50000), (-16729/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩]⟩,
      ⟨⟨(-16729/100000), (28141/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(71/210), (19/56)⟩, ⟨(1071859244714668009/3050312500000000000), (4896739317/10000000000)⟩, (4172683/5000000), (144919/100000), (257169/100000)⟩,
   ⟨(57348579/100000000), (24900941/20000000), (1345651/50000000)⟩, (79280977/5000000), (145007/100000), (64131/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

private theorem checked_rows : (rowsTouching Windows.allWindows 284 284).all
    (fun a => routesRow (massBlock 284 284) a [problem]) := by decide +kernel
theorem all_noisy_rows {i : Fin 840} (low : 284 ≤ i.val) (high : i.val ≤ 284)
    {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows i) : NoisyRowExcluded i a :=
  noisy_block_excludes checked_rows (@hull_noisy) low high member

end Sharp.UniformTail.Mass284To284
#print axioms Sharp.UniformTail.Mass284To284.all_noisy_rows
