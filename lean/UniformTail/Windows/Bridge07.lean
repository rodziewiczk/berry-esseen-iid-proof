module

public import UniformTail.Windows.Band07
public import UniformTail.RootBands.Plan07

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sign224_rows : RootBands.Band224.sheet.rows = sign224.map (fun r => r.val.cell) := by decide +kernel
theorem sign225_rows : RootBands.Band225.sheet.rows = sign225.map (fun r => r.val.cell) := by decide +kernel
theorem sign226_rows : RootBands.Band226.sheet.rows = sign226.map (fun r => r.val.cell) := by decide +kernel
theorem sign227_rows : RootBands.Band227.sheet.rows = sign227.map (fun r => r.val.cell) := by decide +kernel
theorem sign228_rows : RootBands.Band228.sheet.rows = sign228.map (fun r => r.val.cell) := by decide +kernel
theorem sign229_rows : RootBands.Band229.sheet.rows = sign229.map (fun r => r.val.cell) := by decide +kernel
theorem sign230_rows : RootBands.Band230.sheet.rows = sign230.map (fun r => r.val.cell) := by decide +kernel
theorem sign231_rows : RootBands.Band231.sheet.rows = sign231.map (fun r => r.val.cell) := by decide +kernel
theorem sign232_rows : RootBands.Band232.sheet.rows = sign232.map (fun r => r.val.cell) := by decide +kernel
theorem sign233_rows : RootBands.Band233.sheet.rows = sign233.map (fun r => r.val.cell) := by decide +kernel
theorem sign234_rows : RootBands.Band234.sheet.rows = sign234.map (fun r => r.val.cell) := by decide +kernel
theorem sign235_rows : RootBands.Band235.sheet.rows = sign235.map (fun r => r.val.cell) := by decide +kernel
theorem sign236_rows : RootBands.Band236.sheet.rows = sign236.map (fun r => r.val.cell) := by decide +kernel
theorem sign237_rows : RootBands.Band237.sheet.rows = sign237.map (fun r => r.val.cell) := by decide +kernel
theorem sign238_rows : RootBands.Band238.sheet.rows = sign238.map (fun r => r.val.cell) := by decide +kernel
theorem sign239_rows : RootBands.Band239.sheet.rows = sign239.map (fun r => r.val.cell) := by decide +kernel
theorem sign240_rows : RootBands.Band240.sheet.rows = sign240.map (fun r => r.val.cell) := by decide +kernel
theorem sign241_rows : RootBands.Band241.sheet.rows = sign241.map (fun r => r.val.cell) := by decide +kernel
theorem sign242_rows : RootBands.Band242.sheet.rows = sign242.map (fun r => r.val.cell) := by decide +kernel
theorem sign243_rows : RootBands.Band243.sheet.rows = sign243.map (fun r => r.val.cell) := by decide +kernel
theorem sign244_rows : RootBands.Band244.sheet.rows = sign244.map (fun r => r.val.cell) := by decide +kernel
theorem sign245_rows : RootBands.Band245.sheet.rows = sign245.map (fun r => r.val.cell) := by decide +kernel
theorem sign246_rows : RootBands.Band246.sheet.rows = sign246.map (fun r => r.val.cell) := by decide +kernel
theorem sign247_rows : RootBands.Band247.sheet.rows = sign247.map (fun r => r.val.cell) := by decide +kernel
theorem sign248_rows : RootBands.Band248.sheet.rows = sign248.map (fun r => r.val.cell) := by decide +kernel
theorem sign249_rows : RootBands.Band249.sheet.rows = sign249.map (fun r => r.val.cell) := by decide +kernel
theorem sign250_rows : RootBands.Band250.sheet.rows = sign250.map (fun r => r.val.cell) := by decide +kernel
theorem sign251_rows : RootBands.Band251.sheet.rows = sign251.map (fun r => r.val.cell) := by decide +kernel
theorem sign252_rows : RootBands.Band252.sheet.rows = sign252.map (fun r => r.val.cell) := by decide +kernel
theorem sign253_rows : RootBands.Band253.sheet.rows = sign253.map (fun r => r.val.cell) := by decide +kernel
theorem sign254_rows : RootBands.Band254.sheet.rows = sign254.map (fun r => r.val.cell) := by decide +kernel
theorem sign255_rows : RootBands.Band255.sheet.rows = sign255.map (fun r => r.val.cell) := by decide +kernel
theorem band07_rows : RootBands.plan07.rows = band07.map (fun r => r.val.cell) := by
  change [RootBands.Band224.sheet.rows,RootBands.Band225.sheet.rows,RootBands.Band226.sheet.rows,RootBands.Band227.sheet.rows,RootBands.Band228.sheet.rows,RootBands.Band229.sheet.rows,RootBands.Band230.sheet.rows,RootBands.Band231.sheet.rows,RootBands.Band232.sheet.rows,RootBands.Band233.sheet.rows,RootBands.Band234.sheet.rows,RootBands.Band235.sheet.rows,RootBands.Band236.sheet.rows,RootBands.Band237.sheet.rows,RootBands.Band238.sheet.rows,RootBands.Band239.sheet.rows,RootBands.Band240.sheet.rows,RootBands.Band241.sheet.rows,RootBands.Band242.sheet.rows,RootBands.Band243.sheet.rows,RootBands.Band244.sheet.rows,RootBands.Band245.sheet.rows,RootBands.Band246.sheet.rows,RootBands.Band247.sheet.rows,RootBands.Band248.sheet.rows,RootBands.Band249.sheet.rows,RootBands.Band250.sheet.rows,RootBands.Band251.sheet.rows,RootBands.Band252.sheet.rows,RootBands.Band253.sheet.rows,RootBands.Band254.sheet.rows,RootBands.Band255.sheet.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign224_rows (congrArg₂ List.cons sign225_rows (congrArg₂ List.cons sign226_rows (congrArg₂ List.cons sign227_rows (congrArg₂ List.cons sign228_rows (congrArg₂ List.cons sign229_rows (congrArg₂ List.cons sign230_rows (congrArg₂ List.cons sign231_rows (congrArg₂ List.cons sign232_rows (congrArg₂ List.cons sign233_rows (congrArg₂ List.cons sign234_rows (congrArg₂ List.cons sign235_rows (congrArg₂ List.cons sign236_rows (congrArg₂ List.cons sign237_rows (congrArg₂ List.cons sign238_rows (congrArg₂ List.cons sign239_rows (congrArg₂ List.cons sign240_rows (congrArg₂ List.cons sign241_rows (congrArg₂ List.cons sign242_rows (congrArg₂ List.cons sign243_rows (congrArg₂ List.cons sign244_rows (congrArg₂ List.cons sign245_rows (congrArg₂ List.cons sign246_rows (congrArg₂ List.cons sign247_rows (congrArg₂ List.cons sign248_rows (congrArg₂ List.cons sign249_rows (congrArg₂ List.cons sign250_rows (congrArg₂ List.cons sign251_rows (congrArg₂ List.cons sign252_rows (congrArg₂ List.cons sign253_rows (congrArg₂ List.cons sign254_rows (congrArg₂ List.cons sign255_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band07,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
