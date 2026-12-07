module

public import UniformTail.Windows.Band14
public import UniformTail.RootBands.Plan14

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sign448_rows : RootBands.Band448.sheet.rows = sign448.map (fun r => r.val.cell) := by decide +kernel
theorem sign449_rows : RootBands.Band449.sheet.rows = sign449.map (fun r => r.val.cell) := by decide +kernel
theorem sign450_rows : RootBands.Band450.sheet.rows = sign450.map (fun r => r.val.cell) := by decide +kernel
theorem sign451_rows : RootBands.Band451.sheet.rows = sign451.map (fun r => r.val.cell) := by decide +kernel
theorem sign452_rows : RootBands.Band452.sheet.rows = sign452.map (fun r => r.val.cell) := by decide +kernel
theorem sign453_rows : RootBands.Band453.sheet.rows = sign453.map (fun r => r.val.cell) := by decide +kernel
theorem sign454_rows : RootBands.Band454.sheet.rows = sign454.map (fun r => r.val.cell) := by decide +kernel
theorem sign455_rows : RootBands.Band455.sheet.rows = sign455.map (fun r => r.val.cell) := by decide +kernel
theorem sign456_rows : RootBands.Band456.sheet.rows = sign456.map (fun r => r.val.cell) := by decide +kernel
theorem sign457_rows : RootBands.Band457.sheet.rows = sign457.map (fun r => r.val.cell) := by decide +kernel
theorem sign458_rows : RootBands.Band458.sheet.rows = sign458.map (fun r => r.val.cell) := by decide +kernel
theorem sign459_rows : RootBands.Band459.sheet.rows = sign459.map (fun r => r.val.cell) := by decide +kernel
theorem sign460_rows : RootBands.Band460.sheet.rows = sign460.map (fun r => r.val.cell) := by decide +kernel
theorem sign461_rows : RootBands.Band461.sheet.rows = sign461.map (fun r => r.val.cell) := by decide +kernel
theorem sign462_rows : RootBands.Band462.sheet.rows = sign462.map (fun r => r.val.cell) := by decide +kernel
theorem sign463_rows : RootBands.Band463.sheet.rows = sign463.map (fun r => r.val.cell) := by decide +kernel
theorem sign464_rows : RootBands.Band464.sheet.rows = sign464.map (fun r => r.val.cell) := by decide +kernel
theorem sign465_rows : RootBands.Band465.sheet.rows = sign465.map (fun r => r.val.cell) := by decide +kernel
theorem sign466_rows : RootBands.Band466.sheet.rows = sign466.map (fun r => r.val.cell) := by decide +kernel
theorem sign467_rows : RootBands.Band467.sheet.rows = sign467.map (fun r => r.val.cell) := by decide +kernel
theorem sign468_rows : RootBands.Band468.sheet.rows = sign468.map (fun r => r.val.cell) := by decide +kernel
theorem sign469_rows : RootBands.Band469.sheet.rows = sign469.map (fun r => r.val.cell) := by decide +kernel
theorem sign470_rows : RootBands.Band470.sheet.rows = sign470.map (fun r => r.val.cell) := by decide +kernel
theorem sign471_rows : RootBands.Band471.sheet.rows = sign471.map (fun r => r.val.cell) := by decide +kernel
theorem sign472_rows : RootBands.Band472.sheet.rows = sign472.map (fun r => r.val.cell) := by decide +kernel
theorem sign473_rows : RootBands.Band473.sheet.rows = sign473.map (fun r => r.val.cell) := by decide +kernel
theorem sign474_rows : RootBands.Band474.sheet.rows = sign474.map (fun r => r.val.cell) := by decide +kernel
theorem sign475_rows : RootBands.Band475.sheet.rows = sign475.map (fun r => r.val.cell) := by decide +kernel
theorem sign476_rows : RootBands.Band476.sheet.rows = sign476.map (fun r => r.val.cell) := by decide +kernel
theorem sign477_rows : RootBands.Band477.sheet.rows = sign477.map (fun r => r.val.cell) := by decide +kernel
theorem sign478_rows : RootBands.Band478.sheet.rows = sign478.map (fun r => r.val.cell) := by decide +kernel
theorem sign479_rows : RootBands.Band479.sheet.rows = sign479.map (fun r => r.val.cell) := by decide +kernel
theorem band14_rows : RootBands.plan14.rows = band14.map (fun r => r.val.cell) := by
  change [RootBands.Band448.sheet.rows,RootBands.Band449.sheet.rows,RootBands.Band450.sheet.rows,RootBands.Band451.sheet.rows,RootBands.Band452.sheet.rows,RootBands.Band453.sheet.rows,RootBands.Band454.sheet.rows,RootBands.Band455.sheet.rows,RootBands.Band456.sheet.rows,RootBands.Band457.sheet.rows,RootBands.Band458.sheet.rows,RootBands.Band459.sheet.rows,RootBands.Band460.sheet.rows,RootBands.Band461.sheet.rows,RootBands.Band462.sheet.rows,RootBands.Band463.sheet.rows,RootBands.Band464.sheet.rows,RootBands.Band465.sheet.rows,RootBands.Band466.sheet.rows,RootBands.Band467.sheet.rows,RootBands.Band468.sheet.rows,RootBands.Band469.sheet.rows,RootBands.Band470.sheet.rows,RootBands.Band471.sheet.rows,RootBands.Band472.sheet.rows,RootBands.Band473.sheet.rows,RootBands.Band474.sheet.rows,RootBands.Band475.sheet.rows,RootBands.Band476.sheet.rows,RootBands.Band477.sheet.rows,RootBands.Band478.sheet.rows,RootBands.Band479.sheet.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign448_rows (congrArg₂ List.cons sign449_rows (congrArg₂ List.cons sign450_rows (congrArg₂ List.cons sign451_rows (congrArg₂ List.cons sign452_rows (congrArg₂ List.cons sign453_rows (congrArg₂ List.cons sign454_rows (congrArg₂ List.cons sign455_rows (congrArg₂ List.cons sign456_rows (congrArg₂ List.cons sign457_rows (congrArg₂ List.cons sign458_rows (congrArg₂ List.cons sign459_rows (congrArg₂ List.cons sign460_rows (congrArg₂ List.cons sign461_rows (congrArg₂ List.cons sign462_rows (congrArg₂ List.cons sign463_rows (congrArg₂ List.cons sign464_rows (congrArg₂ List.cons sign465_rows (congrArg₂ List.cons sign466_rows (congrArg₂ List.cons sign467_rows (congrArg₂ List.cons sign468_rows (congrArg₂ List.cons sign469_rows (congrArg₂ List.cons sign470_rows (congrArg₂ List.cons sign471_rows (congrArg₂ List.cons sign472_rows (congrArg₂ List.cons sign473_rows (congrArg₂ List.cons sign474_rows (congrArg₂ List.cons sign475_rows (congrArg₂ List.cons sign476_rows (congrArg₂ List.cons sign477_rows (congrArg₂ List.cons sign478_rows (congrArg₂ List.cons sign479_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band14,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
