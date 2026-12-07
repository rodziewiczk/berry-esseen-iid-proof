module

public import UniformTail.Windows.Band01
public import UniformTail.RootBands.Plan01

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sign032_rows : RootBands.Band032.sheet.rows = sign032.map (fun r => r.val.cell) := by decide +kernel
theorem sign033_rows : RootBands.Band033.sheet.rows = sign033.map (fun r => r.val.cell) := by decide +kernel
theorem sign034_rows : RootBands.Band034.sheet.rows = sign034.map (fun r => r.val.cell) := by decide +kernel
theorem sign035_rows : RootBands.Band035.sheet.rows = sign035.map (fun r => r.val.cell) := by decide +kernel
theorem sign036_rows : RootBands.Band036.sheet.rows = sign036.map (fun r => r.val.cell) := by decide +kernel
theorem sign037_rows : RootBands.Band037.sheet.rows = sign037.map (fun r => r.val.cell) := by decide +kernel
theorem sign038_rows : RootBands.Band038.sheet.rows = sign038.map (fun r => r.val.cell) := by decide +kernel
theorem sign039_rows : RootBands.Band039.sheet.rows = sign039.map (fun r => r.val.cell) := by decide +kernel
theorem sign040_rows : RootBands.Band040.sheet.rows = sign040.map (fun r => r.val.cell) := by decide +kernel
theorem sign041_rows : RootBands.Band041.sheet.rows = sign041.map (fun r => r.val.cell) := by decide +kernel
theorem sign042_rows : RootBands.Band042.sheet.rows = sign042.map (fun r => r.val.cell) := by decide +kernel
theorem sign043_rows : RootBands.Band043.sheet.rows = sign043.map (fun r => r.val.cell) := by decide +kernel
theorem sign044_rows : RootBands.Band044.sheet.rows = sign044.map (fun r => r.val.cell) := by decide +kernel
theorem sign045_rows : RootBands.Band045.sheet.rows = sign045.map (fun r => r.val.cell) := by decide +kernel
theorem sign046_rows : RootBands.Band046.sheet.rows = sign046.map (fun r => r.val.cell) := by decide +kernel
theorem sign047_rows : RootBands.Band047.sheet.rows = sign047.map (fun r => r.val.cell) := by decide +kernel
theorem sign048_rows : RootBands.Band048.sheet.rows = sign048.map (fun r => r.val.cell) := by decide +kernel
theorem sign049_rows : RootBands.Band049.sheet.rows = sign049.map (fun r => r.val.cell) := by decide +kernel
theorem sign050_rows : RootBands.Band050.sheet.rows = sign050.map (fun r => r.val.cell) := by decide +kernel
theorem sign051_rows : RootBands.Band051.sheet.rows = sign051.map (fun r => r.val.cell) := by decide +kernel
theorem sign052_rows : RootBands.Band052.sheet.rows = sign052.map (fun r => r.val.cell) := by decide +kernel
theorem sign053_rows : RootBands.Band053.sheet.rows = sign053.map (fun r => r.val.cell) := by decide +kernel
theorem sign054_rows : RootBands.Band054.sheet.rows = sign054.map (fun r => r.val.cell) := by decide +kernel
theorem sign055_rows : RootBands.Band055.sheet.rows = sign055.map (fun r => r.val.cell) := by decide +kernel
theorem sign056_rows : RootBands.Band056.sheet.rows = sign056.map (fun r => r.val.cell) := by decide +kernel
theorem sign057_rows : RootBands.Band057.sheet.rows = sign057.map (fun r => r.val.cell) := by decide +kernel
theorem sign058_rows : RootBands.Band058.sheet.rows = sign058.map (fun r => r.val.cell) := by decide +kernel
theorem sign059_rows : RootBands.Band059.sheet.rows = sign059.map (fun r => r.val.cell) := by decide +kernel
theorem sign060_rows : RootBands.Band060.sheet.rows = sign060.map (fun r => r.val.cell) := by decide +kernel
theorem sign061_rows : RootBands.Band061.sheet.rows = sign061.map (fun r => r.val.cell) := by decide +kernel
theorem sign062_rows : RootBands.Band062.sheet.rows = sign062.map (fun r => r.val.cell) := by decide +kernel
theorem sign063_rows : RootBands.Band063.sheet.rows = sign063.map (fun r => r.val.cell) := by decide +kernel
theorem band01_rows : RootBands.plan01.rows = band01.map (fun r => r.val.cell) := by
  change [RootBands.Band032.sheet.rows,RootBands.Band033.sheet.rows,RootBands.Band034.sheet.rows,RootBands.Band035.sheet.rows,RootBands.Band036.sheet.rows,RootBands.Band037.sheet.rows,RootBands.Band038.sheet.rows,RootBands.Band039.sheet.rows,RootBands.Band040.sheet.rows,RootBands.Band041.sheet.rows,RootBands.Band042.sheet.rows,RootBands.Band043.sheet.rows,RootBands.Band044.sheet.rows,RootBands.Band045.sheet.rows,RootBands.Band046.sheet.rows,RootBands.Band047.sheet.rows,RootBands.Band048.sheet.rows,RootBands.Band049.sheet.rows,RootBands.Band050.sheet.rows,RootBands.Band051.sheet.rows,RootBands.Band052.sheet.rows,RootBands.Band053.sheet.rows,RootBands.Band054.sheet.rows,RootBands.Band055.sheet.rows,RootBands.Band056.sheet.rows,RootBands.Band057.sheet.rows,RootBands.Band058.sheet.rows,RootBands.Band059.sheet.rows,RootBands.Band060.sheet.rows,RootBands.Band061.sheet.rows,RootBands.Band062.sheet.rows,RootBands.Band063.sheet.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign032_rows (congrArg₂ List.cons sign033_rows (congrArg₂ List.cons sign034_rows (congrArg₂ List.cons sign035_rows (congrArg₂ List.cons sign036_rows (congrArg₂ List.cons sign037_rows (congrArg₂ List.cons sign038_rows (congrArg₂ List.cons sign039_rows (congrArg₂ List.cons sign040_rows (congrArg₂ List.cons sign041_rows (congrArg₂ List.cons sign042_rows (congrArg₂ List.cons sign043_rows (congrArg₂ List.cons sign044_rows (congrArg₂ List.cons sign045_rows (congrArg₂ List.cons sign046_rows (congrArg₂ List.cons sign047_rows (congrArg₂ List.cons sign048_rows (congrArg₂ List.cons sign049_rows (congrArg₂ List.cons sign050_rows (congrArg₂ List.cons sign051_rows (congrArg₂ List.cons sign052_rows (congrArg₂ List.cons sign053_rows (congrArg₂ List.cons sign054_rows (congrArg₂ List.cons sign055_rows (congrArg₂ List.cons sign056_rows (congrArg₂ List.cons sign057_rows (congrArg₂ List.cons sign058_rows (congrArg₂ List.cons sign059_rows (congrArg₂ List.cons sign060_rows (congrArg₂ List.cons sign061_rows (congrArg₂ List.cons sign062_rows (congrArg₂ List.cons sign063_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band01,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
