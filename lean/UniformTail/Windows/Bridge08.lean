module

public import UniformTail.Windows.Band08
public import UniformTail.RootBands.Plan08

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sign256_rows : RootBands.Band256.sheet.rows = sign256.map (fun r => r.val.cell) := by decide +kernel
theorem sign257_rows : RootBands.Band257.sheet.rows = sign257.map (fun r => r.val.cell) := by decide +kernel
theorem sign258_rows : RootBands.Band258.sheet.rows = sign258.map (fun r => r.val.cell) := by decide +kernel
theorem sign259_rows : RootBands.Band259.sheet.rows = sign259.map (fun r => r.val.cell) := by decide +kernel
theorem sign260_rows : RootBands.Band260.sheet.rows = sign260.map (fun r => r.val.cell) := by decide +kernel
theorem sign261_rows : RootBands.Band261.sheet.rows = sign261.map (fun r => r.val.cell) := by decide +kernel
theorem sign262_rows : RootBands.Band262.sheet.rows = sign262.map (fun r => r.val.cell) := by decide +kernel
theorem sign263_rows : RootBands.Band263.sheet.rows = sign263.map (fun r => r.val.cell) := by decide +kernel
theorem sign264_rows : RootBands.Band264.sheet.rows = sign264.map (fun r => r.val.cell) := by decide +kernel
theorem sign265_rows : RootBands.Band265.sheet.rows = sign265.map (fun r => r.val.cell) := by decide +kernel
theorem sign266_rows : RootBands.Band266.sheet.rows = sign266.map (fun r => r.val.cell) := by decide +kernel
theorem sign267_rows : RootBands.Band267.sheet.rows = sign267.map (fun r => r.val.cell) := by decide +kernel
theorem sign268_rows : RootBands.Band268.sheet.rows = sign268.map (fun r => r.val.cell) := by decide +kernel
theorem sign269_rows : RootBands.Band269.sheet.rows = sign269.map (fun r => r.val.cell) := by decide +kernel
theorem sign270_rows : RootBands.Band270.sheet.rows = sign270.map (fun r => r.val.cell) := by decide +kernel
theorem sign271_rows : RootBands.Band271.sheet.rows = sign271.map (fun r => r.val.cell) := by decide +kernel
theorem sign272_rows : RootBands.Band272.sheet.rows = sign272.map (fun r => r.val.cell) := by decide +kernel
theorem sign273_rows : RootBands.Band273.sheet.rows = sign273.map (fun r => r.val.cell) := by decide +kernel
theorem sign274_rows : RootBands.Band274.sheet.rows = sign274.map (fun r => r.val.cell) := by decide +kernel
theorem sign275_rows : RootBands.Band275.sheet.rows = sign275.map (fun r => r.val.cell) := by decide +kernel
theorem sign276_rows : RootBands.Band276.sheet.rows = sign276.map (fun r => r.val.cell) := by decide +kernel
theorem sign277_rows : RootBands.Band277.sheet.rows = sign277.map (fun r => r.val.cell) := by decide +kernel
theorem sign278_rows : RootBands.Band278.sheet.rows = sign278.map (fun r => r.val.cell) := by decide +kernel
theorem sign279_rows : RootBands.Band279.sheet.rows = sign279.map (fun r => r.val.cell) := by decide +kernel
theorem sign280_rows : RootBands.Band280.sheet.rows = sign280.map (fun r => r.val.cell) := by decide +kernel
theorem sign281_rows : RootBands.Band281.sheet.rows = sign281.map (fun r => r.val.cell) := by decide +kernel
theorem sign282_rows : RootBands.Band282.sheet.rows = sign282.map (fun r => r.val.cell) := by decide +kernel
theorem sign283_rows : RootBands.Band283.sheet.rows = sign283.map (fun r => r.val.cell) := by decide +kernel
theorem sign284_rows : RootBands.Band284.sheet.rows = sign284.map (fun r => r.val.cell) := by decide +kernel
theorem sign285_rows : RootBands.Band285.sheet.rows = sign285.map (fun r => r.val.cell) := by decide +kernel
theorem sign286_rows : RootBands.Band286.sheet.rows = sign286.map (fun r => r.val.cell) := by decide +kernel
theorem sign287_rows : RootBands.Band287.sheet.rows = sign287.map (fun r => r.val.cell) := by decide +kernel
theorem band08_rows : RootBands.plan08.rows = band08.map (fun r => r.val.cell) := by
  change [RootBands.Band256.sheet.rows,RootBands.Band257.sheet.rows,RootBands.Band258.sheet.rows,RootBands.Band259.sheet.rows,RootBands.Band260.sheet.rows,RootBands.Band261.sheet.rows,RootBands.Band262.sheet.rows,RootBands.Band263.sheet.rows,RootBands.Band264.sheet.rows,RootBands.Band265.sheet.rows,RootBands.Band266.sheet.rows,RootBands.Band267.sheet.rows,RootBands.Band268.sheet.rows,RootBands.Band269.sheet.rows,RootBands.Band270.sheet.rows,RootBands.Band271.sheet.rows,RootBands.Band272.sheet.rows,RootBands.Band273.sheet.rows,RootBands.Band274.sheet.rows,RootBands.Band275.sheet.rows,RootBands.Band276.sheet.rows,RootBands.Band277.sheet.rows,RootBands.Band278.sheet.rows,RootBands.Band279.sheet.rows,RootBands.Band280.sheet.rows,RootBands.Band281.sheet.rows,RootBands.Band282.sheet.rows,RootBands.Band283.sheet.rows,RootBands.Band284.sheet.rows,RootBands.Band285.sheet.rows,RootBands.Band286.sheet.rows,RootBands.Band287.sheet.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign256_rows (congrArg₂ List.cons sign257_rows (congrArg₂ List.cons sign258_rows (congrArg₂ List.cons sign259_rows (congrArg₂ List.cons sign260_rows (congrArg₂ List.cons sign261_rows (congrArg₂ List.cons sign262_rows (congrArg₂ List.cons sign263_rows (congrArg₂ List.cons sign264_rows (congrArg₂ List.cons sign265_rows (congrArg₂ List.cons sign266_rows (congrArg₂ List.cons sign267_rows (congrArg₂ List.cons sign268_rows (congrArg₂ List.cons sign269_rows (congrArg₂ List.cons sign270_rows (congrArg₂ List.cons sign271_rows (congrArg₂ List.cons sign272_rows (congrArg₂ List.cons sign273_rows (congrArg₂ List.cons sign274_rows (congrArg₂ List.cons sign275_rows (congrArg₂ List.cons sign276_rows (congrArg₂ List.cons sign277_rows (congrArg₂ List.cons sign278_rows (congrArg₂ List.cons sign279_rows (congrArg₂ List.cons sign280_rows (congrArg₂ List.cons sign281_rows (congrArg₂ List.cons sign282_rows (congrArg₂ List.cons sign283_rows (congrArg₂ List.cons sign284_rows (congrArg₂ List.cons sign285_rows (congrArg₂ List.cons sign286_rows (congrArg₂ List.cons sign287_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band08,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
