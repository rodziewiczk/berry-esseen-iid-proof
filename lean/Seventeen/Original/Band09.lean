module
public import Seventeen.Windows.Band09
public import Seventeen.Projection.Band09
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Seventeen.Windows
open Projection
theorem sign288_rows : signed288.rows =
    sign288.map (fun w => w.val.cell) := by decide +kernel
theorem sign289_rows : signed289.rows =
    sign289.map (fun w => w.val.cell) := by decide +kernel
theorem sign290_rows : signed290.rows =
    sign290.map (fun w => w.val.cell) := by decide +kernel
theorem sign291_rows : signed291.rows =
    sign291.map (fun w => w.val.cell) := by decide +kernel
theorem sign292_rows : signed292.rows =
    sign292.map (fun w => w.val.cell) := by decide +kernel
theorem sign293_rows : signed293.rows =
    sign293.map (fun w => w.val.cell) := by decide +kernel
theorem sign294_rows : signed294.rows =
    sign294.map (fun w => w.val.cell) := by decide +kernel
theorem sign295_rows : signed295.rows =
    sign295.map (fun w => w.val.cell) := by decide +kernel
theorem sign296_rows : signed296.rows =
    sign296.map (fun w => w.val.cell) := by decide +kernel
theorem sign297_rows : signed297.rows =
    sign297.map (fun w => w.val.cell) := by decide +kernel
theorem sign298_rows : signed298.rows =
    sign298.map (fun w => w.val.cell) := by decide +kernel
theorem sign299_rows : signed299.rows =
    sign299.map (fun w => w.val.cell) := by decide +kernel
theorem sign300_rows : signed300.rows =
    sign300.map (fun w => w.val.cell) := by decide +kernel
theorem sign301_rows : signed301.rows =
    sign301.map (fun w => w.val.cell) := by decide +kernel
theorem sign302_rows : signed302.rows =
    sign302.map (fun w => w.val.cell) := by decide +kernel
theorem sign303_rows : signed303.rows =
    sign303.map (fun w => w.val.cell) := by decide +kernel
theorem sign304_rows : signed304.rows =
    sign304.map (fun w => w.val.cell) := by decide +kernel
theorem sign305_rows : signed305.rows =
    sign305.map (fun w => w.val.cell) := by decide +kernel
theorem sign306_rows : signed306.rows =
    sign306.map (fun w => w.val.cell) := by decide +kernel
theorem sign307_rows : signed307.rows =
    sign307.map (fun w => w.val.cell) := by decide +kernel
theorem sign308_rows : signed308.rows =
    sign308.map (fun w => w.val.cell) := by decide +kernel
theorem sign309_rows : signed309.rows =
    sign309.map (fun w => w.val.cell) := by decide +kernel
theorem sign310_rows : signed310.rows =
    sign310.map (fun w => w.val.cell) := by decide +kernel
theorem sign311_rows : signed311.rows =
    sign311.map (fun w => w.val.cell) := by decide +kernel
theorem sign312_rows : signed312.rows =
    sign312.map (fun w => w.val.cell) := by decide +kernel
theorem sign313_rows : signed313.rows =
    sign313.map (fun w => w.val.cell) := by decide +kernel
theorem sign314_rows : signed314.rows =
    sign314.map (fun w => w.val.cell) := by decide +kernel
theorem sign315_rows : signed315.rows =
    sign315.map (fun w => w.val.cell) := by decide +kernel
theorem sign316_rows : signed316.rows =
    sign316.map (fun w => w.val.cell) := by decide +kernel
theorem sign317_rows : signed317.rows =
    sign317.map (fun w => w.val.cell) := by decide +kernel
theorem sign318_rows : signed318.rows =
    sign318.map (fun w => w.val.cell) := by decide +kernel
theorem sign319_rows : signed319.rows =
    sign319.map (fun w => w.val.cell) := by decide +kernel
theorem band09_rows : (Jump.BandPlan.replay certifiedBand09).rows = band09.map (fun r => r.val.cell) := by
  change [signed288.rows,signed289.rows,signed290.rows,signed291.rows,signed292.rows,signed293.rows,signed294.rows,signed295.rows,signed296.rows,signed297.rows,signed298.rows,signed299.rows,signed300.rows,signed301.rows,signed302.rows,signed303.rows,signed304.rows,signed305.rows,signed306.rows,signed307.rows,signed308.rows,signed309.rows,signed310.rows,signed311.rows,signed312.rows,signed313.rows,signed314.rows,signed315.rows,signed316.rows,signed317.rows,signed318.rows,signed319.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign288_rows (congrArg₂ List.cons sign289_rows (congrArg₂ List.cons sign290_rows (congrArg₂ List.cons sign291_rows (congrArg₂ List.cons sign292_rows (congrArg₂ List.cons sign293_rows (congrArg₂ List.cons sign294_rows (congrArg₂ List.cons sign295_rows (congrArg₂ List.cons sign296_rows (congrArg₂ List.cons sign297_rows (congrArg₂ List.cons sign298_rows (congrArg₂ List.cons sign299_rows (congrArg₂ List.cons sign300_rows (congrArg₂ List.cons sign301_rows (congrArg₂ List.cons sign302_rows (congrArg₂ List.cons sign303_rows (congrArg₂ List.cons sign304_rows (congrArg₂ List.cons sign305_rows (congrArg₂ List.cons sign306_rows (congrArg₂ List.cons sign307_rows (congrArg₂ List.cons sign308_rows (congrArg₂ List.cons sign309_rows (congrArg₂ List.cons sign310_rows (congrArg₂ List.cons sign311_rows (congrArg₂ List.cons sign312_rows (congrArg₂ List.cons sign313_rows (congrArg₂ List.cons sign314_rows (congrArg₂ List.cons sign315_rows (congrArg₂ List.cons sign316_rows (congrArg₂ List.cons sign317_rows (congrArg₂ List.cons sign318_rows (congrArg₂ List.cons sign319_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band09,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]
end Sharp.Seventeen.Windows
