module
public import Seventeen.Windows.Band04
public import Seventeen.Projection.Band04
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Seventeen.Windows
open Projection
theorem sign128_rows : signed128.rows =
    sign128.map (fun w => w.val.cell) := by decide +kernel
theorem sign129_rows : signed129.rows =
    sign129.map (fun w => w.val.cell) := by decide +kernel
theorem sign130_rows : signed130.rows =
    sign130.map (fun w => w.val.cell) := by decide +kernel
theorem sign131_rows : signed131.rows =
    sign131.map (fun w => w.val.cell) := by decide +kernel
theorem sign132_rows : signed132.rows =
    sign132.map (fun w => w.val.cell) := by decide +kernel
theorem sign133_rows : signed133.rows =
    sign133.map (fun w => w.val.cell) := by decide +kernel
theorem sign134_rows : signed134.rows =
    sign134.map (fun w => w.val.cell) := by decide +kernel
theorem sign135_rows : signed135.rows =
    sign135.map (fun w => w.val.cell) := by decide +kernel
theorem sign136_rows : signed136.rows =
    sign136.map (fun w => w.val.cell) := by decide +kernel
theorem sign137_rows : signed137.rows =
    sign137.map (fun w => w.val.cell) := by decide +kernel
theorem sign138_rows : signed138.rows =
    sign138.map (fun w => w.val.cell) := by decide +kernel
theorem sign139_rows : signed139.rows =
    sign139.map (fun w => w.val.cell) := by decide +kernel
theorem sign140_rows : signed140.rows =
    sign140.map (fun w => w.val.cell) := by decide +kernel
theorem sign141_rows : signed141.rows =
    sign141.map (fun w => w.val.cell) := by decide +kernel
theorem sign142_rows : signed142.rows =
    sign142.map (fun w => w.val.cell) := by decide +kernel
theorem sign143_rows : signed143.rows =
    sign143.map (fun w => w.val.cell) := by decide +kernel
theorem sign144_rows : signed144.rows =
    sign144.map (fun w => w.val.cell) := by decide +kernel
theorem sign145_rows : signed145.rows =
    sign145.map (fun w => w.val.cell) := by decide +kernel
theorem sign146_rows : signed146.rows =
    sign146.map (fun w => w.val.cell) := by decide +kernel
theorem sign147_rows : signed147.rows =
    sign147.map (fun w => w.val.cell) := by decide +kernel
theorem sign148_rows : signed148.rows =
    sign148.map (fun w => w.val.cell) := by decide +kernel
theorem sign149_rows : signed149.rows =
    sign149.map (fun w => w.val.cell) := by decide +kernel
theorem sign150_rows : signed150.rows =
    sign150.map (fun w => w.val.cell) := by decide +kernel
theorem sign151_rows : signed151.rows =
    sign151.map (fun w => w.val.cell) := by decide +kernel
theorem sign152_rows : signed152.rows =
    sign152.map (fun w => w.val.cell) := by decide +kernel
theorem sign153_rows : signed153.rows =
    sign153.map (fun w => w.val.cell) := by decide +kernel
theorem sign154_rows : signed154.rows =
    sign154.map (fun w => w.val.cell) := by decide +kernel
theorem sign155_rows : signed155.rows =
    sign155.map (fun w => w.val.cell) := by decide +kernel
theorem sign156_rows : signed156.rows =
    sign156.map (fun w => w.val.cell) := by decide +kernel
theorem sign157_rows : signed157.rows =
    sign157.map (fun w => w.val.cell) := by decide +kernel
theorem sign158_rows : signed158.rows =
    sign158.map (fun w => w.val.cell) := by decide +kernel
theorem sign159_rows : signed159.rows =
    sign159.map (fun w => w.val.cell) := by decide +kernel
theorem band04_rows : (Jump.BandPlan.replay certifiedBand04).rows = band04.map (fun r => r.val.cell) := by
  change [signed128.rows,signed129.rows,signed130.rows,signed131.rows,signed132.rows,signed133.rows,signed134.rows,signed135.rows,signed136.rows,signed137.rows,signed138.rows,signed139.rows,signed140.rows,signed141.rows,signed142.rows,signed143.rows,signed144.rows,signed145.rows,signed146.rows,signed147.rows,signed148.rows,signed149.rows,signed150.rows,signed151.rows,signed152.rows,signed153.rows,signed154.rows,signed155.rows,signed156.rows,signed157.rows,signed158.rows,signed159.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign128_rows (congrArg₂ List.cons sign129_rows (congrArg₂ List.cons sign130_rows (congrArg₂ List.cons sign131_rows (congrArg₂ List.cons sign132_rows (congrArg₂ List.cons sign133_rows (congrArg₂ List.cons sign134_rows (congrArg₂ List.cons sign135_rows (congrArg₂ List.cons sign136_rows (congrArg₂ List.cons sign137_rows (congrArg₂ List.cons sign138_rows (congrArg₂ List.cons sign139_rows (congrArg₂ List.cons sign140_rows (congrArg₂ List.cons sign141_rows (congrArg₂ List.cons sign142_rows (congrArg₂ List.cons sign143_rows (congrArg₂ List.cons sign144_rows (congrArg₂ List.cons sign145_rows (congrArg₂ List.cons sign146_rows (congrArg₂ List.cons sign147_rows (congrArg₂ List.cons sign148_rows (congrArg₂ List.cons sign149_rows (congrArg₂ List.cons sign150_rows (congrArg₂ List.cons sign151_rows (congrArg₂ List.cons sign152_rows (congrArg₂ List.cons sign153_rows (congrArg₂ List.cons sign154_rows (congrArg₂ List.cons sign155_rows (congrArg₂ List.cons sign156_rows (congrArg₂ List.cons sign157_rows (congrArg₂ List.cons sign158_rows (congrArg₂ List.cons sign159_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band04,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]
end Sharp.Seventeen.Windows
