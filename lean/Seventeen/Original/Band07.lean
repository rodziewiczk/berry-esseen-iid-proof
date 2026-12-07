module
public import Seventeen.Windows.Band07
public import Seventeen.Projection.Band07
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Seventeen.Windows
open Projection
theorem sign224_rows : signed224.rows =
    sign224.map (fun w => w.val.cell) := by decide +kernel
theorem sign225_rows : signed225.rows =
    sign225.map (fun w => w.val.cell) := by decide +kernel
theorem sign226_rows : signed226.rows =
    sign226.map (fun w => w.val.cell) := by decide +kernel
theorem sign227_rows : signed227.rows =
    sign227.map (fun w => w.val.cell) := by decide +kernel
theorem sign228_rows : signed228.rows =
    sign228.map (fun w => w.val.cell) := by decide +kernel
theorem sign229_rows : signed229.rows =
    sign229.map (fun w => w.val.cell) := by decide +kernel
theorem sign230_rows : signed230.rows =
    sign230.map (fun w => w.val.cell) := by decide +kernel
theorem sign231_rows : signed231.rows =
    sign231.map (fun w => w.val.cell) := by decide +kernel
theorem sign232_rows : signed232.rows =
    sign232.map (fun w => w.val.cell) := by decide +kernel
theorem sign233_rows : signed233.rows =
    sign233.map (fun w => w.val.cell) := by decide +kernel
theorem sign234_rows : signed234.rows =
    sign234.map (fun w => w.val.cell) := by decide +kernel
theorem sign235_rows : signed235.rows =
    sign235.map (fun w => w.val.cell) := by decide +kernel
theorem sign236_rows : signed236.rows =
    sign236.map (fun w => w.val.cell) := by decide +kernel
theorem sign237_rows : signed237.rows =
    sign237.map (fun w => w.val.cell) := by decide +kernel
theorem sign238_rows : signed238.rows =
    sign238.map (fun w => w.val.cell) := by decide +kernel
theorem sign239_rows : signed239.rows =
    sign239.map (fun w => w.val.cell) := by decide +kernel
theorem sign240_rows : signed240.rows =
    sign240.map (fun w => w.val.cell) := by decide +kernel
theorem sign241_rows : signed241.rows =
    sign241.map (fun w => w.val.cell) := by decide +kernel
theorem sign242_rows : signed242.rows =
    sign242.map (fun w => w.val.cell) := by decide +kernel
theorem sign243_rows : signed243.rows =
    sign243.map (fun w => w.val.cell) := by decide +kernel
theorem sign244_rows : signed244.rows =
    sign244.map (fun w => w.val.cell) := by decide +kernel
theorem sign245_rows : signed245.rows =
    sign245.map (fun w => w.val.cell) := by decide +kernel
theorem sign246_rows : signed246.rows =
    sign246.map (fun w => w.val.cell) := by decide +kernel
theorem sign247_rows : signed247.rows =
    sign247.map (fun w => w.val.cell) := by decide +kernel
theorem sign248_rows : signed248.rows =
    sign248.map (fun w => w.val.cell) := by decide +kernel
theorem sign249_rows : signed249.rows =
    sign249.map (fun w => w.val.cell) := by decide +kernel
theorem sign250_rows : signed250.rows =
    sign250.map (fun w => w.val.cell) := by decide +kernel
theorem sign251_rows : signed251.rows =
    sign251.map (fun w => w.val.cell) := by decide +kernel
theorem sign252_rows : signed252.rows =
    sign252.map (fun w => w.val.cell) := by decide +kernel
theorem sign253_rows : signed253.rows =
    sign253.map (fun w => w.val.cell) := by decide +kernel
theorem sign254_rows : signed254.rows =
    sign254.map (fun w => w.val.cell) := by decide +kernel
theorem sign255_rows : signed255.rows =
    sign255.map (fun w => w.val.cell) := by decide +kernel
theorem band07_rows : (Jump.BandPlan.replay certifiedBand07).rows = band07.map (fun r => r.val.cell) := by
  change [signed224.rows,signed225.rows,signed226.rows,signed227.rows,signed228.rows,signed229.rows,signed230.rows,signed231.rows,signed232.rows,signed233.rows,signed234.rows,signed235.rows,signed236.rows,signed237.rows,signed238.rows,signed239.rows,signed240.rows,signed241.rows,signed242.rows,signed243.rows,signed244.rows,signed245.rows,signed246.rows,signed247.rows,signed248.rows,signed249.rows,signed250.rows,signed251.rows,signed252.rows,signed253.rows,signed254.rows,signed255.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign224_rows (congrArg₂ List.cons sign225_rows (congrArg₂ List.cons sign226_rows (congrArg₂ List.cons sign227_rows (congrArg₂ List.cons sign228_rows (congrArg₂ List.cons sign229_rows (congrArg₂ List.cons sign230_rows (congrArg₂ List.cons sign231_rows (congrArg₂ List.cons sign232_rows (congrArg₂ List.cons sign233_rows (congrArg₂ List.cons sign234_rows (congrArg₂ List.cons sign235_rows (congrArg₂ List.cons sign236_rows (congrArg₂ List.cons sign237_rows (congrArg₂ List.cons sign238_rows (congrArg₂ List.cons sign239_rows (congrArg₂ List.cons sign240_rows (congrArg₂ List.cons sign241_rows (congrArg₂ List.cons sign242_rows (congrArg₂ List.cons sign243_rows (congrArg₂ List.cons sign244_rows (congrArg₂ List.cons sign245_rows (congrArg₂ List.cons sign246_rows (congrArg₂ List.cons sign247_rows (congrArg₂ List.cons sign248_rows (congrArg₂ List.cons sign249_rows (congrArg₂ List.cons sign250_rows (congrArg₂ List.cons sign251_rows (congrArg₂ List.cons sign252_rows (congrArg₂ List.cons sign253_rows (congrArg₂ List.cons sign254_rows (congrArg₂ List.cons sign255_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band07,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]
end Sharp.Seventeen.Windows
