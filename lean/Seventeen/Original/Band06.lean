module
public import Seventeen.Windows.Band06
public import Seventeen.Projection.Band06
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Seventeen.Windows
open Projection
theorem sign192_rows : signed192.rows =
    sign192.map (fun w => w.val.cell) := by decide +kernel
theorem sign193_rows : signed193.rows =
    sign193.map (fun w => w.val.cell) := by decide +kernel
theorem sign194_rows : signed194.rows =
    sign194.map (fun w => w.val.cell) := by decide +kernel
theorem sign195_rows : signed195.rows =
    sign195.map (fun w => w.val.cell) := by decide +kernel
theorem sign196_rows : signed196.rows =
    sign196.map (fun w => w.val.cell) := by decide +kernel
theorem sign197_rows : signed197.rows =
    sign197.map (fun w => w.val.cell) := by decide +kernel
theorem sign198_rows : signed198.rows =
    sign198.map (fun w => w.val.cell) := by decide +kernel
theorem sign199_rows : signed199.rows =
    sign199.map (fun w => w.val.cell) := by decide +kernel
theorem sign200_rows : signed200.rows =
    sign200.map (fun w => w.val.cell) := by decide +kernel
theorem sign201_rows : signed201.rows =
    sign201.map (fun w => w.val.cell) := by decide +kernel
theorem sign202_rows : signed202.rows =
    sign202.map (fun w => w.val.cell) := by decide +kernel
theorem sign203_rows : signed203.rows =
    sign203.map (fun w => w.val.cell) := by decide +kernel
theorem sign204_rows : signed204.rows =
    sign204.map (fun w => w.val.cell) := by decide +kernel
theorem sign205_rows : signed205.rows =
    sign205.map (fun w => w.val.cell) := by decide +kernel
theorem sign206_rows : signed206.rows =
    sign206.map (fun w => w.val.cell) := by decide +kernel
theorem sign207_rows : signed207.rows =
    sign207.map (fun w => w.val.cell) := by decide +kernel
theorem sign208_rows : signed208.rows =
    sign208.map (fun w => w.val.cell) := by decide +kernel
theorem sign209_rows : signed209.rows =
    sign209.map (fun w => w.val.cell) := by decide +kernel
theorem sign210_rows : signed210.rows =
    sign210.map (fun w => w.val.cell) := by decide +kernel
theorem sign211_rows : signed211.rows =
    sign211.map (fun w => w.val.cell) := by decide +kernel
theorem sign212_rows : signed212.rows =
    sign212.map (fun w => w.val.cell) := by decide +kernel
theorem sign213_rows : signed213.rows =
    sign213.map (fun w => w.val.cell) := by decide +kernel
theorem sign214_rows : signed214.rows =
    sign214.map (fun w => w.val.cell) := by decide +kernel
theorem sign215_rows : signed215.rows =
    sign215.map (fun w => w.val.cell) := by decide +kernel
theorem sign216_rows : signed216.rows =
    sign216.map (fun w => w.val.cell) := by decide +kernel
theorem sign217_rows : signed217.rows =
    sign217.map (fun w => w.val.cell) := by decide +kernel
theorem sign218_rows : signed218.rows =
    sign218.map (fun w => w.val.cell) := by decide +kernel
theorem sign219_rows : signed219.rows =
    sign219.map (fun w => w.val.cell) := by decide +kernel
theorem sign220_rows : signed220.rows =
    sign220.map (fun w => w.val.cell) := by decide +kernel
theorem sign221_rows : signed221.rows =
    sign221.map (fun w => w.val.cell) := by decide +kernel
theorem sign222_rows : signed222.rows =
    sign222.map (fun w => w.val.cell) := by decide +kernel
theorem sign223_rows : signed223.rows =
    sign223.map (fun w => w.val.cell) := by decide +kernel
theorem band06_rows : (Jump.BandPlan.replay certifiedBand06).rows = band06.map (fun r => r.val.cell) := by
  change [signed192.rows,signed193.rows,signed194.rows,signed195.rows,signed196.rows,signed197.rows,signed198.rows,signed199.rows,signed200.rows,signed201.rows,signed202.rows,signed203.rows,signed204.rows,signed205.rows,signed206.rows,signed207.rows,signed208.rows,signed209.rows,signed210.rows,signed211.rows,signed212.rows,signed213.rows,signed214.rows,signed215.rows,signed216.rows,signed217.rows,signed218.rows,signed219.rows,signed220.rows,signed221.rows,signed222.rows,signed223.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign192_rows (congrArg₂ List.cons sign193_rows (congrArg₂ List.cons sign194_rows (congrArg₂ List.cons sign195_rows (congrArg₂ List.cons sign196_rows (congrArg₂ List.cons sign197_rows (congrArg₂ List.cons sign198_rows (congrArg₂ List.cons sign199_rows (congrArg₂ List.cons sign200_rows (congrArg₂ List.cons sign201_rows (congrArg₂ List.cons sign202_rows (congrArg₂ List.cons sign203_rows (congrArg₂ List.cons sign204_rows (congrArg₂ List.cons sign205_rows (congrArg₂ List.cons sign206_rows (congrArg₂ List.cons sign207_rows (congrArg₂ List.cons sign208_rows (congrArg₂ List.cons sign209_rows (congrArg₂ List.cons sign210_rows (congrArg₂ List.cons sign211_rows (congrArg₂ List.cons sign212_rows (congrArg₂ List.cons sign213_rows (congrArg₂ List.cons sign214_rows (congrArg₂ List.cons sign215_rows (congrArg₂ List.cons sign216_rows (congrArg₂ List.cons sign217_rows (congrArg₂ List.cons sign218_rows (congrArg₂ List.cons sign219_rows (congrArg₂ List.cons sign220_rows (congrArg₂ List.cons sign221_rows (congrArg₂ List.cons sign222_rows (congrArg₂ List.cons sign223_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band06,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]
end Sharp.Seventeen.Windows
