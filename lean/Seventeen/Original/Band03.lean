module
public import Seventeen.Windows.Band03
public import Seventeen.Projection.Band03
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Seventeen.Windows
open Projection
theorem sign096_rows : signed096.rows =
    sign096.map (fun w => w.val.cell) := by decide +kernel
theorem sign097_rows : signed097.rows =
    sign097.map (fun w => w.val.cell) := by decide +kernel
theorem sign098_rows : signed098.rows =
    sign098.map (fun w => w.val.cell) := by decide +kernel
theorem sign099_rows : signed099.rows =
    sign099.map (fun w => w.val.cell) := by decide +kernel
theorem sign100_rows : signed100.rows =
    sign100.map (fun w => w.val.cell) := by decide +kernel
theorem sign101_rows : signed101.rows =
    sign101.map (fun w => w.val.cell) := by decide +kernel
theorem sign102_rows : signed102.rows =
    sign102.map (fun w => w.val.cell) := by decide +kernel
theorem sign103_rows : signed103.rows =
    sign103.map (fun w => w.val.cell) := by decide +kernel
theorem sign104_rows : signed104.rows =
    sign104.map (fun w => w.val.cell) := by decide +kernel
theorem sign105_rows : signed105.rows =
    sign105.map (fun w => w.val.cell) := by decide +kernel
theorem sign106_rows : signed106.rows =
    sign106.map (fun w => w.val.cell) := by decide +kernel
theorem sign107_rows : signed107.rows =
    sign107.map (fun w => w.val.cell) := by decide +kernel
theorem sign108_rows : signed108.rows =
    sign108.map (fun w => w.val.cell) := by decide +kernel
theorem sign109_rows : signed109.rows =
    sign109.map (fun w => w.val.cell) := by decide +kernel
theorem sign110_rows : signed110.rows =
    sign110.map (fun w => w.val.cell) := by decide +kernel
theorem sign111_rows : signed111.rows =
    sign111.map (fun w => w.val.cell) := by decide +kernel
theorem sign112_rows : signed112.rows =
    sign112.map (fun w => w.val.cell) := by decide +kernel
theorem sign113_rows : signed113.rows =
    sign113.map (fun w => w.val.cell) := by decide +kernel
theorem sign114_rows : signed114.rows =
    sign114.map (fun w => w.val.cell) := by decide +kernel
theorem sign115_rows : signed115.rows =
    sign115.map (fun w => w.val.cell) := by decide +kernel
theorem sign116_rows : signed116.rows =
    sign116.map (fun w => w.val.cell) := by decide +kernel
theorem sign117_rows : signed117.rows =
    sign117.map (fun w => w.val.cell) := by decide +kernel
theorem sign118_rows : signed118.rows =
    sign118.map (fun w => w.val.cell) := by decide +kernel
theorem sign119_rows : signed119.rows =
    sign119.map (fun w => w.val.cell) := by decide +kernel
theorem sign120_rows : signed120.rows =
    sign120.map (fun w => w.val.cell) := by decide +kernel
theorem sign121_rows : signed121.rows =
    sign121.map (fun w => w.val.cell) := by decide +kernel
theorem sign122_rows : signed122.rows =
    sign122.map (fun w => w.val.cell) := by decide +kernel
theorem sign123_rows : signed123.rows =
    sign123.map (fun w => w.val.cell) := by decide +kernel
theorem sign124_rows : signed124.rows =
    sign124.map (fun w => w.val.cell) := by decide +kernel
theorem sign125_rows : signed125.rows =
    sign125.map (fun w => w.val.cell) := by decide +kernel
theorem sign126_rows : signed126.rows =
    sign126.map (fun w => w.val.cell) := by decide +kernel
theorem sign127_rows : signed127.rows =
    sign127.map (fun w => w.val.cell) := by decide +kernel
theorem band03_rows : (Jump.BandPlan.replay certifiedBand03).rows = band03.map (fun r => r.val.cell) := by
  change [signed096.rows,signed097.rows,signed098.rows,signed099.rows,signed100.rows,signed101.rows,signed102.rows,signed103.rows,signed104.rows,signed105.rows,signed106.rows,signed107.rows,signed108.rows,signed109.rows,signed110.rows,signed111.rows,signed112.rows,signed113.rows,signed114.rows,signed115.rows,signed116.rows,signed117.rows,signed118.rows,signed119.rows,signed120.rows,signed121.rows,signed122.rows,signed123.rows,signed124.rows,signed125.rows,signed126.rows,signed127.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign096_rows (congrArg₂ List.cons sign097_rows (congrArg₂ List.cons sign098_rows (congrArg₂ List.cons sign099_rows (congrArg₂ List.cons sign100_rows (congrArg₂ List.cons sign101_rows (congrArg₂ List.cons sign102_rows (congrArg₂ List.cons sign103_rows (congrArg₂ List.cons sign104_rows (congrArg₂ List.cons sign105_rows (congrArg₂ List.cons sign106_rows (congrArg₂ List.cons sign107_rows (congrArg₂ List.cons sign108_rows (congrArg₂ List.cons sign109_rows (congrArg₂ List.cons sign110_rows (congrArg₂ List.cons sign111_rows (congrArg₂ List.cons sign112_rows (congrArg₂ List.cons sign113_rows (congrArg₂ List.cons sign114_rows (congrArg₂ List.cons sign115_rows (congrArg₂ List.cons sign116_rows (congrArg₂ List.cons sign117_rows (congrArg₂ List.cons sign118_rows (congrArg₂ List.cons sign119_rows (congrArg₂ List.cons sign120_rows (congrArg₂ List.cons sign121_rows (congrArg₂ List.cons sign122_rows (congrArg₂ List.cons sign123_rows (congrArg₂ List.cons sign124_rows (congrArg₂ List.cons sign125_rows (congrArg₂ List.cons sign126_rows (congrArg₂ List.cons sign127_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band03,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]
end Sharp.Seventeen.Windows
