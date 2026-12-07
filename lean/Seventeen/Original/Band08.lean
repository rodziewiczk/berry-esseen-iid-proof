module
public import Seventeen.Windows.Band08
public import Seventeen.Projection.Band08
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Seventeen.Windows
open Projection
theorem sign256_rows : signed256.rows =
    sign256.map (fun w => w.val.cell) := by decide +kernel
theorem sign257_rows : signed257.rows =
    sign257.map (fun w => w.val.cell) := by decide +kernel
theorem sign258_rows : signed258.rows =
    sign258.map (fun w => w.val.cell) := by decide +kernel
theorem sign259_rows : signed259.rows =
    sign259.map (fun w => w.val.cell) := by decide +kernel
theorem sign260_rows : signed260.rows =
    sign260.map (fun w => w.val.cell) := by decide +kernel
theorem sign261_rows : signed261.rows =
    sign261.map (fun w => w.val.cell) := by decide +kernel
theorem sign262_rows : signed262.rows =
    sign262.map (fun w => w.val.cell) := by decide +kernel
theorem sign263_rows : signed263.rows =
    sign263.map (fun w => w.val.cell) := by decide +kernel
theorem sign264_rows : signed264.rows =
    sign264.map (fun w => w.val.cell) := by decide +kernel
theorem sign265_rows : signed265.rows =
    sign265.map (fun w => w.val.cell) := by decide +kernel
theorem sign266_rows : signed266.rows =
    sign266.map (fun w => w.val.cell) := by decide +kernel
theorem sign267_rows : signed267.rows =
    sign267.map (fun w => w.val.cell) := by decide +kernel
theorem sign268_rows : signed268.rows =
    sign268.map (fun w => w.val.cell) := by decide +kernel
theorem sign269_rows : signed269.rows =
    sign269.map (fun w => w.val.cell) := by decide +kernel
theorem sign270_rows : signed270.rows =
    sign270.map (fun w => w.val.cell) := by decide +kernel
theorem sign271_rows : signed271.rows =
    sign271.map (fun w => w.val.cell) := by decide +kernel
theorem sign272_rows : signed272.rows =
    sign272.map (fun w => w.val.cell) := by decide +kernel
theorem sign273_rows : signed273.rows =
    sign273.map (fun w => w.val.cell) := by decide +kernel
theorem sign274_rows : signed274.rows =
    sign274.map (fun w => w.val.cell) := by decide +kernel
theorem sign275_rows : signed275.rows =
    sign275.map (fun w => w.val.cell) := by decide +kernel
theorem sign276_rows : signed276.rows =
    sign276.map (fun w => w.val.cell) := by decide +kernel
theorem sign277_rows : signed277.rows =
    sign277.map (fun w => w.val.cell) := by decide +kernel
theorem sign278_rows : signed278.rows =
    sign278.map (fun w => w.val.cell) := by decide +kernel
theorem sign279_rows : signed279.rows =
    sign279.map (fun w => w.val.cell) := by decide +kernel
theorem sign280_rows : signed280.rows =
    sign280.map (fun w => w.val.cell) := by decide +kernel
theorem sign281_rows : signed281.rows =
    sign281.map (fun w => w.val.cell) := by decide +kernel
theorem sign282_rows : signed282.rows =
    sign282.map (fun w => w.val.cell) := by decide +kernel
theorem sign283_rows : signed283.rows =
    sign283.map (fun w => w.val.cell) := by decide +kernel
theorem sign284_rows : signed284.rows =
    sign284.map (fun w => w.val.cell) := by decide +kernel
theorem sign285_rows : signed285.rows =
    sign285.map (fun w => w.val.cell) := by decide +kernel
theorem sign286_rows : signed286.rows =
    sign286.map (fun w => w.val.cell) := by decide +kernel
theorem sign287_rows : signed287.rows =
    sign287.map (fun w => w.val.cell) := by decide +kernel
theorem band08_rows : (Jump.BandPlan.replay certifiedBand08).rows = band08.map (fun r => r.val.cell) := by
  change [signed256.rows,signed257.rows,signed258.rows,signed259.rows,signed260.rows,signed261.rows,signed262.rows,signed263.rows,signed264.rows,signed265.rows,signed266.rows,signed267.rows,signed268.rows,signed269.rows,signed270.rows,signed271.rows,signed272.rows,signed273.rows,signed274.rows,signed275.rows,signed276.rows,signed277.rows,signed278.rows,signed279.rows,signed280.rows,signed281.rows,signed282.rows,signed283.rows,signed284.rows,signed285.rows,signed286.rows,signed287.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign256_rows (congrArg₂ List.cons sign257_rows (congrArg₂ List.cons sign258_rows (congrArg₂ List.cons sign259_rows (congrArg₂ List.cons sign260_rows (congrArg₂ List.cons sign261_rows (congrArg₂ List.cons sign262_rows (congrArg₂ List.cons sign263_rows (congrArg₂ List.cons sign264_rows (congrArg₂ List.cons sign265_rows (congrArg₂ List.cons sign266_rows (congrArg₂ List.cons sign267_rows (congrArg₂ List.cons sign268_rows (congrArg₂ List.cons sign269_rows (congrArg₂ List.cons sign270_rows (congrArg₂ List.cons sign271_rows (congrArg₂ List.cons sign272_rows (congrArg₂ List.cons sign273_rows (congrArg₂ List.cons sign274_rows (congrArg₂ List.cons sign275_rows (congrArg₂ List.cons sign276_rows (congrArg₂ List.cons sign277_rows (congrArg₂ List.cons sign278_rows (congrArg₂ List.cons sign279_rows (congrArg₂ List.cons sign280_rows (congrArg₂ List.cons sign281_rows (congrArg₂ List.cons sign282_rows (congrArg₂ List.cons sign283_rows (congrArg₂ List.cons sign284_rows (congrArg₂ List.cons sign285_rows (congrArg₂ List.cons sign286_rows (congrArg₂ List.cons sign287_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band08,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]
end Sharp.Seventeen.Windows
