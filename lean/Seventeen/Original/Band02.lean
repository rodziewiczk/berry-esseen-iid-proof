module
public import Seventeen.Windows.Band02
public import Seventeen.Projection.Band02
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Seventeen.Windows
open Projection
theorem sign064_rows : signed064.rows =
    sign064.map (fun w => w.val.cell) := by decide +kernel
theorem sign065_rows : signed065.rows =
    sign065.map (fun w => w.val.cell) := by decide +kernel
theorem sign066_rows : signed066.rows =
    sign066.map (fun w => w.val.cell) := by decide +kernel
theorem sign067_rows : signed067.rows =
    sign067.map (fun w => w.val.cell) := by decide +kernel
theorem sign068_rows : signed068.rows =
    sign068.map (fun w => w.val.cell) := by decide +kernel
theorem sign069_rows : signed069.rows =
    sign069.map (fun w => w.val.cell) := by decide +kernel
theorem sign070_rows : signed070.rows =
    sign070.map (fun w => w.val.cell) := by decide +kernel
theorem sign071_rows : signed071.rows =
    sign071.map (fun w => w.val.cell) := by decide +kernel
theorem sign072_rows : signed072.rows =
    sign072.map (fun w => w.val.cell) := by decide +kernel
theorem sign073_rows : signed073.rows =
    sign073.map (fun w => w.val.cell) := by decide +kernel
theorem sign074_rows : signed074.rows =
    sign074.map (fun w => w.val.cell) := by decide +kernel
theorem sign075_rows : signed075.rows =
    sign075.map (fun w => w.val.cell) := by decide +kernel
theorem sign076_rows : signed076.rows =
    sign076.map (fun w => w.val.cell) := by decide +kernel
theorem sign077_rows : signed077.rows =
    sign077.map (fun w => w.val.cell) := by decide +kernel
theorem sign078_rows : signed078.rows =
    sign078.map (fun w => w.val.cell) := by decide +kernel
theorem sign079_rows : signed079.rows =
    sign079.map (fun w => w.val.cell) := by decide +kernel
theorem sign080_rows : signed080.rows =
    sign080.map (fun w => w.val.cell) := by decide +kernel
theorem sign081_rows : signed081.rows =
    sign081.map (fun w => w.val.cell) := by decide +kernel
theorem sign082_rows : signed082.rows =
    sign082.map (fun w => w.val.cell) := by decide +kernel
theorem sign083_rows : signed083.rows =
    sign083.map (fun w => w.val.cell) := by decide +kernel
theorem sign084_rows : signed084.rows =
    sign084.map (fun w => w.val.cell) := by decide +kernel
theorem sign085_rows : signed085.rows =
    sign085.map (fun w => w.val.cell) := by decide +kernel
theorem sign086_rows : signed086.rows =
    sign086.map (fun w => w.val.cell) := by decide +kernel
theorem sign087_rows : signed087.rows =
    sign087.map (fun w => w.val.cell) := by decide +kernel
theorem sign088_rows : signed088.rows =
    sign088.map (fun w => w.val.cell) := by decide +kernel
theorem sign089_rows : signed089.rows =
    sign089.map (fun w => w.val.cell) := by decide +kernel
theorem sign090_rows : signed090.rows =
    sign090.map (fun w => w.val.cell) := by decide +kernel
theorem sign091_rows : signed091.rows =
    sign091.map (fun w => w.val.cell) := by decide +kernel
theorem sign092_rows : signed092.rows =
    sign092.map (fun w => w.val.cell) := by decide +kernel
theorem sign093_rows : signed093.rows =
    sign093.map (fun w => w.val.cell) := by decide +kernel
theorem sign094_rows : signed094.rows =
    sign094.map (fun w => w.val.cell) := by decide +kernel
theorem sign095_rows : signed095.rows =
    sign095.map (fun w => w.val.cell) := by decide +kernel
theorem band02_rows : (Jump.BandPlan.replay certifiedBand02).rows = band02.map (fun r => r.val.cell) := by
  change [signed064.rows,signed065.rows,signed066.rows,signed067.rows,signed068.rows,signed069.rows,signed070.rows,signed071.rows,signed072.rows,signed073.rows,signed074.rows,signed075.rows,signed076.rows,signed077.rows,signed078.rows,signed079.rows,signed080.rows,signed081.rows,signed082.rows,signed083.rows,signed084.rows,signed085.rows,signed086.rows,signed087.rows,signed088.rows,signed089.rows,signed090.rows,signed091.rows,signed092.rows,signed093.rows,signed094.rows,signed095.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign064_rows (congrArg₂ List.cons sign065_rows (congrArg₂ List.cons sign066_rows (congrArg₂ List.cons sign067_rows (congrArg₂ List.cons sign068_rows (congrArg₂ List.cons sign069_rows (congrArg₂ List.cons sign070_rows (congrArg₂ List.cons sign071_rows (congrArg₂ List.cons sign072_rows (congrArg₂ List.cons sign073_rows (congrArg₂ List.cons sign074_rows (congrArg₂ List.cons sign075_rows (congrArg₂ List.cons sign076_rows (congrArg₂ List.cons sign077_rows (congrArg₂ List.cons sign078_rows (congrArg₂ List.cons sign079_rows (congrArg₂ List.cons sign080_rows (congrArg₂ List.cons sign081_rows (congrArg₂ List.cons sign082_rows (congrArg₂ List.cons sign083_rows (congrArg₂ List.cons sign084_rows (congrArg₂ List.cons sign085_rows (congrArg₂ List.cons sign086_rows (congrArg₂ List.cons sign087_rows (congrArg₂ List.cons sign088_rows (congrArg₂ List.cons sign089_rows (congrArg₂ List.cons sign090_rows (congrArg₂ List.cons sign091_rows (congrArg₂ List.cons sign092_rows (congrArg₂ List.cons sign093_rows (congrArg₂ List.cons sign094_rows (congrArg₂ List.cons sign095_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band02,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]
end Sharp.Seventeen.Windows
