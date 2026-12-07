module

public import UniformTail.Windows.Band03
public import UniformTail.RootBands.Plan03

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sign096_rows : RootBands.Band096.sheet.rows = sign096.map (fun r => r.val.cell) := by decide +kernel
theorem sign097_rows : RootBands.Band097.sheet.rows = sign097.map (fun r => r.val.cell) := by decide +kernel
theorem sign098_rows : RootBands.Band098.sheet.rows = sign098.map (fun r => r.val.cell) := by decide +kernel
theorem sign099_rows : RootBands.Band099.sheet.rows = sign099.map (fun r => r.val.cell) := by decide +kernel
theorem sign100_rows : RootBands.Band100.sheet.rows = sign100.map (fun r => r.val.cell) := by decide +kernel
theorem sign101_rows : RootBands.Band101.sheet.rows = sign101.map (fun r => r.val.cell) := by decide +kernel
theorem sign102_rows : RootBands.Band102.sheet.rows = sign102.map (fun r => r.val.cell) := by decide +kernel
theorem sign103_rows : RootBands.Band103.sheet.rows = sign103.map (fun r => r.val.cell) := by decide +kernel
theorem sign104_rows : RootBands.Band104.sheet.rows = sign104.map (fun r => r.val.cell) := by decide +kernel
theorem sign105_rows : RootBands.Band105.sheet.rows = sign105.map (fun r => r.val.cell) := by decide +kernel
theorem sign106_rows : RootBands.Band106.sheet.rows = sign106.map (fun r => r.val.cell) := by decide +kernel
theorem sign107_rows : RootBands.Band107.sheet.rows = sign107.map (fun r => r.val.cell) := by decide +kernel
theorem sign108_rows : RootBands.Band108.sheet.rows = sign108.map (fun r => r.val.cell) := by decide +kernel
theorem sign109_rows : RootBands.Band109.sheet.rows = sign109.map (fun r => r.val.cell) := by decide +kernel
theorem sign110_rows : RootBands.Band110.sheet.rows = sign110.map (fun r => r.val.cell) := by decide +kernel
theorem sign111_rows : RootBands.Band111.sheet.rows = sign111.map (fun r => r.val.cell) := by decide +kernel
theorem sign112_rows : RootBands.Band112.sheet.rows = sign112.map (fun r => r.val.cell) := by decide +kernel
theorem sign113_rows : RootBands.Band113.sheet.rows = sign113.map (fun r => r.val.cell) := by decide +kernel
theorem sign114_rows : RootBands.Band114.sheet.rows = sign114.map (fun r => r.val.cell) := by decide +kernel
theorem sign115_rows : RootBands.Band115.sheet.rows = sign115.map (fun r => r.val.cell) := by decide +kernel
theorem sign116_rows : RootBands.Band116.sheet.rows = sign116.map (fun r => r.val.cell) := by decide +kernel
theorem sign117_rows : RootBands.Band117.sheet.rows = sign117.map (fun r => r.val.cell) := by decide +kernel
theorem sign118_rows : RootBands.Band118.sheet.rows = sign118.map (fun r => r.val.cell) := by decide +kernel
theorem sign119_rows : RootBands.Band119.sheet.rows = sign119.map (fun r => r.val.cell) := by decide +kernel
theorem sign120_rows : RootBands.Band120.sheet.rows = sign120.map (fun r => r.val.cell) := by decide +kernel
theorem sign121_rows : RootBands.Band121.sheet.rows = sign121.map (fun r => r.val.cell) := by decide +kernel
theorem sign122_rows : RootBands.Band122.sheet.rows = sign122.map (fun r => r.val.cell) := by decide +kernel
theorem sign123_rows : RootBands.Band123.sheet.rows = sign123.map (fun r => r.val.cell) := by decide +kernel
theorem sign124_rows : RootBands.Band124.sheet.rows = sign124.map (fun r => r.val.cell) := by decide +kernel
theorem sign125_rows : RootBands.Band125.sheet.rows = sign125.map (fun r => r.val.cell) := by decide +kernel
theorem sign126_rows : RootBands.Band126.sheet.rows = sign126.map (fun r => r.val.cell) := by decide +kernel
theorem sign127_rows : RootBands.Band127.sheet.rows = sign127.map (fun r => r.val.cell) := by decide +kernel
theorem band03_rows : RootBands.plan03.rows = band03.map (fun r => r.val.cell) := by
  change [RootBands.Band096.sheet.rows,RootBands.Band097.sheet.rows,RootBands.Band098.sheet.rows,RootBands.Band099.sheet.rows,RootBands.Band100.sheet.rows,RootBands.Band101.sheet.rows,RootBands.Band102.sheet.rows,RootBands.Band103.sheet.rows,RootBands.Band104.sheet.rows,RootBands.Band105.sheet.rows,RootBands.Band106.sheet.rows,RootBands.Band107.sheet.rows,RootBands.Band108.sheet.rows,RootBands.Band109.sheet.rows,RootBands.Band110.sheet.rows,RootBands.Band111.sheet.rows,RootBands.Band112.sheet.rows,RootBands.Band113.sheet.rows,RootBands.Band114.sheet.rows,RootBands.Band115.sheet.rows,RootBands.Band116.sheet.rows,RootBands.Band117.sheet.rows,RootBands.Band118.sheet.rows,RootBands.Band119.sheet.rows,RootBands.Band120.sheet.rows,RootBands.Band121.sheet.rows,RootBands.Band122.sheet.rows,RootBands.Band123.sheet.rows,RootBands.Band124.sheet.rows,RootBands.Band125.sheet.rows,RootBands.Band126.sheet.rows,RootBands.Band127.sheet.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign096_rows (congrArg₂ List.cons sign097_rows (congrArg₂ List.cons sign098_rows (congrArg₂ List.cons sign099_rows (congrArg₂ List.cons sign100_rows (congrArg₂ List.cons sign101_rows (congrArg₂ List.cons sign102_rows (congrArg₂ List.cons sign103_rows (congrArg₂ List.cons sign104_rows (congrArg₂ List.cons sign105_rows (congrArg₂ List.cons sign106_rows (congrArg₂ List.cons sign107_rows (congrArg₂ List.cons sign108_rows (congrArg₂ List.cons sign109_rows (congrArg₂ List.cons sign110_rows (congrArg₂ List.cons sign111_rows (congrArg₂ List.cons sign112_rows (congrArg₂ List.cons sign113_rows (congrArg₂ List.cons sign114_rows (congrArg₂ List.cons sign115_rows (congrArg₂ List.cons sign116_rows (congrArg₂ List.cons sign117_rows (congrArg₂ List.cons sign118_rows (congrArg₂ List.cons sign119_rows (congrArg₂ List.cons sign120_rows (congrArg₂ List.cons sign121_rows (congrArg₂ List.cons sign122_rows (congrArg₂ List.cons sign123_rows (congrArg₂ List.cons sign124_rows (congrArg₂ List.cons sign125_rows (congrArg₂ List.cons sign126_rows (congrArg₂ List.cons sign127_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band03,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
