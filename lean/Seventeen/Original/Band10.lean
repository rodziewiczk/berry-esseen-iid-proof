module
public import Seventeen.Windows.Band10
public import Seventeen.Projection.Band10
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Seventeen.Windows
open Projection
theorem sign320_rows : signed320.rows =
    sign320.map (fun w => w.val.cell) := by decide +kernel
theorem sign321_rows : signed321.rows =
    sign321.map (fun w => w.val.cell) := by decide +kernel
theorem sign322_rows : signed322.rows =
    sign322.map (fun w => w.val.cell) := by decide +kernel
theorem sign323_rows : signed323.rows =
    sign323.map (fun w => w.val.cell) := by decide +kernel
theorem sign324_rows : signed324.rows =
    sign324.map (fun w => w.val.cell) := by decide +kernel
theorem sign325_rows : signed325.rows =
    sign325.map (fun w => w.val.cell) := by decide +kernel
theorem sign326_rows : signed326.rows =
    sign326.map (fun w => w.val.cell) := by decide +kernel
theorem sign327_rows : signed327.rows =
    sign327.map (fun w => w.val.cell) := by decide +kernel
theorem sign328_rows : signed328.rows =
    sign328.map (fun w => w.val.cell) := by decide +kernel
theorem sign329_rows : signed329.rows =
    sign329.map (fun w => w.val.cell) := by decide +kernel
theorem sign330_rows : signed330.rows =
    sign330.map (fun w => w.val.cell) := by decide +kernel
theorem sign331_rows : signed331.rows =
    sign331.map (fun w => w.val.cell) := by decide +kernel
theorem sign332_rows : signed332.rows =
    sign332.map (fun w => w.val.cell) := by decide +kernel
theorem sign333_rows : signed333.rows =
    sign333.map (fun w => w.val.cell) := by decide +kernel
theorem sign334_rows : signed334.rows =
    sign334.map (fun w => w.val.cell) := by decide +kernel
theorem sign335_rows : signed335.rows =
    sign335.map (fun w => w.val.cell) := by decide +kernel
theorem sign336_rows : signed336.rows =
    sign336.map (fun w => w.val.cell) := by decide +kernel
theorem sign337_rows : signed337.rows =
    sign337.map (fun w => w.val.cell) := by decide +kernel
theorem sign338_rows : signed338.rows =
    sign338.map (fun w => w.val.cell) := by decide +kernel
theorem sign339_rows : signed339.rows =
    sign339.map (fun w => w.val.cell) := by decide +kernel
theorem sign340_rows : signed340.rows =
    sign340.map (fun w => w.val.cell) := by decide +kernel
theorem sign341_rows : signed341.rows =
    sign341.map (fun w => w.val.cell) := by decide +kernel
theorem sign342_rows : signed342.rows =
    sign342.map (fun w => w.val.cell) := by decide +kernel
theorem sign343_rows : signed343.rows =
    sign343.map (fun w => w.val.cell) := by decide +kernel
theorem sign344_rows : signed344.rows =
    sign344.map (fun w => w.val.cell) := by decide +kernel
theorem sign345_rows : signed345.rows =
    sign345.map (fun w => w.val.cell) := by decide +kernel
theorem sign346_rows : signed346.rows =
    sign346.map (fun w => w.val.cell) := by decide +kernel
theorem sign347_rows : signed347.rows =
    sign347.map (fun w => w.val.cell) := by decide +kernel
theorem sign348_rows : signed348.rows =
    sign348.map (fun w => w.val.cell) := by decide +kernel
theorem sign349_rows : signed349.rows =
    sign349.map (fun w => w.val.cell) := by decide +kernel
theorem sign350_rows : signed350.rows =
    sign350.map (fun w => w.val.cell) := by decide +kernel
theorem sign351_rows : signed351.rows =
    sign351.map (fun w => w.val.cell) := by decide +kernel
theorem band10_rows : (Jump.BandPlan.replay certifiedBand10).rows = band10.map (fun r => r.val.cell) := by
  change [signed320.rows,signed321.rows,signed322.rows,signed323.rows,signed324.rows,signed325.rows,signed326.rows,signed327.rows,signed328.rows,signed329.rows,signed330.rows,signed331.rows,signed332.rows,signed333.rows,signed334.rows,signed335.rows,signed336.rows,signed337.rows,signed338.rows,signed339.rows,signed340.rows,signed341.rows,signed342.rows,signed343.rows,signed344.rows,signed345.rows,signed346.rows,signed347.rows,signed348.rows,signed349.rows,signed350.rows,signed351.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign320_rows (congrArg₂ List.cons sign321_rows (congrArg₂ List.cons sign322_rows (congrArg₂ List.cons sign323_rows (congrArg₂ List.cons sign324_rows (congrArg₂ List.cons sign325_rows (congrArg₂ List.cons sign326_rows (congrArg₂ List.cons sign327_rows (congrArg₂ List.cons sign328_rows (congrArg₂ List.cons sign329_rows (congrArg₂ List.cons sign330_rows (congrArg₂ List.cons sign331_rows (congrArg₂ List.cons sign332_rows (congrArg₂ List.cons sign333_rows (congrArg₂ List.cons sign334_rows (congrArg₂ List.cons sign335_rows (congrArg₂ List.cons sign336_rows (congrArg₂ List.cons sign337_rows (congrArg₂ List.cons sign338_rows (congrArg₂ List.cons sign339_rows (congrArg₂ List.cons sign340_rows (congrArg₂ List.cons sign341_rows (congrArg₂ List.cons sign342_rows (congrArg₂ List.cons sign343_rows (congrArg₂ List.cons sign344_rows (congrArg₂ List.cons sign345_rows (congrArg₂ List.cons sign346_rows (congrArg₂ List.cons sign347_rows (congrArg₂ List.cons sign348_rows (congrArg₂ List.cons sign349_rows (congrArg₂ List.cons sign350_rows (congrArg₂ List.cons sign351_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band10,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]
end Sharp.Seventeen.Windows
