module
public import Seventeen.Windows.Band01
public import Seventeen.Projection.Band01
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Seventeen.Windows
open Projection
theorem sign032_rows : signed032.rows =
    sign032.map (fun w => w.val.cell) := by decide +kernel
theorem sign033_rows : signed033.rows =
    sign033.map (fun w => w.val.cell) := by decide +kernel
theorem sign034_rows : signed034.rows =
    sign034.map (fun w => w.val.cell) := by decide +kernel
theorem sign035_rows : signed035.rows =
    sign035.map (fun w => w.val.cell) := by decide +kernel
theorem sign036_rows : signed036.rows =
    sign036.map (fun w => w.val.cell) := by decide +kernel
theorem sign037_rows : signed037.rows =
    sign037.map (fun w => w.val.cell) := by decide +kernel
theorem sign038_rows : signed038.rows =
    sign038.map (fun w => w.val.cell) := by decide +kernel
theorem sign039_rows : signed039.rows =
    sign039.map (fun w => w.val.cell) := by decide +kernel
theorem sign040_rows : signed040.rows =
    sign040.map (fun w => w.val.cell) := by decide +kernel
theorem sign041_rows : signed041.rows =
    sign041.map (fun w => w.val.cell) := by decide +kernel
theorem sign042_rows : signed042.rows =
    sign042.map (fun w => w.val.cell) := by decide +kernel
theorem sign043_rows : signed043.rows =
    sign043.map (fun w => w.val.cell) := by decide +kernel
theorem sign044_rows : signed044.rows =
    sign044.map (fun w => w.val.cell) := by decide +kernel
theorem sign045_rows : signed045.rows =
    sign045.map (fun w => w.val.cell) := by decide +kernel
theorem sign046_rows : signed046.rows =
    sign046.map (fun w => w.val.cell) := by decide +kernel
theorem sign047_rows : signed047.rows =
    sign047.map (fun w => w.val.cell) := by decide +kernel
theorem sign048_rows : signed048.rows =
    sign048.map (fun w => w.val.cell) := by decide +kernel
theorem sign049_rows : signed049.rows =
    sign049.map (fun w => w.val.cell) := by decide +kernel
theorem sign050_rows : signed050.rows =
    sign050.map (fun w => w.val.cell) := by decide +kernel
theorem sign051_rows : signed051.rows =
    sign051.map (fun w => w.val.cell) := by decide +kernel
theorem sign052_rows : signed052.rows =
    sign052.map (fun w => w.val.cell) := by decide +kernel
theorem sign053_rows : signed053.rows =
    sign053.map (fun w => w.val.cell) := by decide +kernel
theorem sign054_rows : signed054.rows =
    sign054.map (fun w => w.val.cell) := by decide +kernel
theorem sign055_rows : signed055.rows =
    sign055.map (fun w => w.val.cell) := by decide +kernel
theorem sign056_rows : signed056.rows =
    sign056.map (fun w => w.val.cell) := by decide +kernel
theorem sign057_rows : signed057.rows =
    sign057.map (fun w => w.val.cell) := by decide +kernel
theorem sign058_rows : signed058.rows =
    sign058.map (fun w => w.val.cell) := by decide +kernel
theorem sign059_rows : signed059.rows =
    sign059.map (fun w => w.val.cell) := by decide +kernel
theorem sign060_rows : signed060.rows =
    sign060.map (fun w => w.val.cell) := by decide +kernel
theorem sign061_rows : signed061.rows =
    sign061.map (fun w => w.val.cell) := by decide +kernel
theorem sign062_rows : signed062.rows =
    sign062.map (fun w => w.val.cell) := by decide +kernel
theorem sign063_rows : signed063.rows =
    sign063.map (fun w => w.val.cell) := by decide +kernel
theorem band01_rows : (Jump.BandPlan.replay certifiedBand01).rows = band01.map (fun r => r.val.cell) := by
  change [signed032.rows,signed033.rows,signed034.rows,signed035.rows,signed036.rows,signed037.rows,signed038.rows,signed039.rows,signed040.rows,signed041.rows,signed042.rows,signed043.rows,signed044.rows,signed045.rows,signed046.rows,signed047.rows,signed048.rows,signed049.rows,signed050.rows,signed051.rows,signed052.rows,signed053.rows,signed054.rows,signed055.rows,signed056.rows,signed057.rows,signed058.rows,signed059.rows,signed060.rows,signed061.rows,signed062.rows,signed063.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign032_rows (congrArg₂ List.cons sign033_rows (congrArg₂ List.cons sign034_rows (congrArg₂ List.cons sign035_rows (congrArg₂ List.cons sign036_rows (congrArg₂ List.cons sign037_rows (congrArg₂ List.cons sign038_rows (congrArg₂ List.cons sign039_rows (congrArg₂ List.cons sign040_rows (congrArg₂ List.cons sign041_rows (congrArg₂ List.cons sign042_rows (congrArg₂ List.cons sign043_rows (congrArg₂ List.cons sign044_rows (congrArg₂ List.cons sign045_rows (congrArg₂ List.cons sign046_rows (congrArg₂ List.cons sign047_rows (congrArg₂ List.cons sign048_rows (congrArg₂ List.cons sign049_rows (congrArg₂ List.cons sign050_rows (congrArg₂ List.cons sign051_rows (congrArg₂ List.cons sign052_rows (congrArg₂ List.cons sign053_rows (congrArg₂ List.cons sign054_rows (congrArg₂ List.cons sign055_rows (congrArg₂ List.cons sign056_rows (congrArg₂ List.cons sign057_rows (congrArg₂ List.cons sign058_rows (congrArg₂ List.cons sign059_rows (congrArg₂ List.cons sign060_rows (congrArg₂ List.cons sign061_rows (congrArg₂ List.cons sign062_rows (congrArg₂ List.cons sign063_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band01,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]
end Sharp.Seventeen.Windows
