module

public import UniformTail.Windows.Band09
public import UniformTail.RootBands.Plan09

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sign288_rows : RootBands.Band288.sheet.rows = sign288.map (fun r => r.val.cell) := by decide +kernel
theorem sign289_rows : RootBands.Band289.sheet.rows = sign289.map (fun r => r.val.cell) := by decide +kernel
theorem sign290_rows : RootBands.Band290.sheet.rows = sign290.map (fun r => r.val.cell) := by decide +kernel
theorem sign291_rows : RootBands.Band291.sheet.rows = sign291.map (fun r => r.val.cell) := by decide +kernel
theorem sign292_rows : RootBands.Band292.sheet.rows = sign292.map (fun r => r.val.cell) := by decide +kernel
theorem sign293_rows : RootBands.Band293.sheet.rows = sign293.map (fun r => r.val.cell) := by decide +kernel
theorem sign294_rows : RootBands.Band294.sheet.rows = sign294.map (fun r => r.val.cell) := by decide +kernel
theorem sign295_rows : RootBands.Band295.sheet.rows = sign295.map (fun r => r.val.cell) := by decide +kernel
theorem sign296_rows : RootBands.Band296.sheet.rows = sign296.map (fun r => r.val.cell) := by decide +kernel
theorem sign297_rows : RootBands.Band297.sheet.rows = sign297.map (fun r => r.val.cell) := by decide +kernel
theorem sign298_rows : RootBands.Band298.sheet.rows = sign298.map (fun r => r.val.cell) := by decide +kernel
theorem sign299_rows : RootBands.Band299.sheet.rows = sign299.map (fun r => r.val.cell) := by decide +kernel
theorem sign300_rows : RootBands.Band300.sheet.rows = sign300.map (fun r => r.val.cell) := by decide +kernel
theorem sign301_rows : RootBands.Band301.sheet.rows = sign301.map (fun r => r.val.cell) := by decide +kernel
theorem sign302_rows : RootBands.Band302.sheet.rows = sign302.map (fun r => r.val.cell) := by decide +kernel
theorem sign303_rows : RootBands.Band303.sheet.rows = sign303.map (fun r => r.val.cell) := by decide +kernel
theorem sign304_rows : RootBands.Band304.sheet.rows = sign304.map (fun r => r.val.cell) := by decide +kernel
theorem sign305_rows : RootBands.Band305.sheet.rows = sign305.map (fun r => r.val.cell) := by decide +kernel
theorem sign306_rows : RootBands.Band306.sheet.rows = sign306.map (fun r => r.val.cell) := by decide +kernel
theorem sign307_rows : RootBands.Band307.sheet.rows = sign307.map (fun r => r.val.cell) := by decide +kernel
theorem sign308_rows : RootBands.Band308.sheet.rows = sign308.map (fun r => r.val.cell) := by decide +kernel
theorem sign309_rows : RootBands.Band309.sheet.rows = sign309.map (fun r => r.val.cell) := by decide +kernel
theorem sign310_rows : RootBands.Band310.sheet.rows = sign310.map (fun r => r.val.cell) := by decide +kernel
theorem sign311_rows : RootBands.Band311.sheet.rows = sign311.map (fun r => r.val.cell) := by decide +kernel
theorem sign312_rows : RootBands.Band312.sheet.rows = sign312.map (fun r => r.val.cell) := by decide +kernel
theorem sign313_rows : RootBands.Band313.sheet.rows = sign313.map (fun r => r.val.cell) := by decide +kernel
theorem sign314_rows : RootBands.Band314.sheet.rows = sign314.map (fun r => r.val.cell) := by decide +kernel
theorem sign315_rows : RootBands.Band315.sheet.rows = sign315.map (fun r => r.val.cell) := by decide +kernel
theorem sign316_rows : RootBands.Band316.sheet.rows = sign316.map (fun r => r.val.cell) := by decide +kernel
theorem sign317_rows : RootBands.Band317.sheet.rows = sign317.map (fun r => r.val.cell) := by decide +kernel
theorem sign318_rows : RootBands.Band318.sheet.rows = sign318.map (fun r => r.val.cell) := by decide +kernel
theorem sign319_rows : RootBands.Band319.sheet.rows = sign319.map (fun r => r.val.cell) := by decide +kernel
theorem band09_rows : RootBands.plan09.rows = band09.map (fun r => r.val.cell) := by
  change [RootBands.Band288.sheet.rows,RootBands.Band289.sheet.rows,RootBands.Band290.sheet.rows,RootBands.Band291.sheet.rows,RootBands.Band292.sheet.rows,RootBands.Band293.sheet.rows,RootBands.Band294.sheet.rows,RootBands.Band295.sheet.rows,RootBands.Band296.sheet.rows,RootBands.Band297.sheet.rows,RootBands.Band298.sheet.rows,RootBands.Band299.sheet.rows,RootBands.Band300.sheet.rows,RootBands.Band301.sheet.rows,RootBands.Band302.sheet.rows,RootBands.Band303.sheet.rows,RootBands.Band304.sheet.rows,RootBands.Band305.sheet.rows,RootBands.Band306.sheet.rows,RootBands.Band307.sheet.rows,RootBands.Band308.sheet.rows,RootBands.Band309.sheet.rows,RootBands.Band310.sheet.rows,RootBands.Band311.sheet.rows,RootBands.Band312.sheet.rows,RootBands.Band313.sheet.rows,RootBands.Band314.sheet.rows,RootBands.Band315.sheet.rows,RootBands.Band316.sheet.rows,RootBands.Band317.sheet.rows,RootBands.Band318.sheet.rows,RootBands.Band319.sheet.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign288_rows (congrArg₂ List.cons sign289_rows (congrArg₂ List.cons sign290_rows (congrArg₂ List.cons sign291_rows (congrArg₂ List.cons sign292_rows (congrArg₂ List.cons sign293_rows (congrArg₂ List.cons sign294_rows (congrArg₂ List.cons sign295_rows (congrArg₂ List.cons sign296_rows (congrArg₂ List.cons sign297_rows (congrArg₂ List.cons sign298_rows (congrArg₂ List.cons sign299_rows (congrArg₂ List.cons sign300_rows (congrArg₂ List.cons sign301_rows (congrArg₂ List.cons sign302_rows (congrArg₂ List.cons sign303_rows (congrArg₂ List.cons sign304_rows (congrArg₂ List.cons sign305_rows (congrArg₂ List.cons sign306_rows (congrArg₂ List.cons sign307_rows (congrArg₂ List.cons sign308_rows (congrArg₂ List.cons sign309_rows (congrArg₂ List.cons sign310_rows (congrArg₂ List.cons sign311_rows (congrArg₂ List.cons sign312_rows (congrArg₂ List.cons sign313_rows (congrArg₂ List.cons sign314_rows (congrArg₂ List.cons sign315_rows (congrArg₂ List.cons sign316_rows (congrArg₂ List.cons sign317_rows (congrArg₂ List.cons sign318_rows (congrArg₂ List.cons sign319_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band09,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
