module

public import UniformTail.Windows.Band13
public import UniformTail.RootBands.Plan13

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sign416_rows : RootBands.Band416.sheet.rows = sign416.map (fun r => r.val.cell) := by decide +kernel
theorem sign417_rows : RootBands.Band417.sheet.rows = sign417.map (fun r => r.val.cell) := by decide +kernel
theorem sign418_rows : RootBands.Band418.sheet.rows = sign418.map (fun r => r.val.cell) := by decide +kernel
theorem sign419_rows : RootBands.Band419.sheet.rows = sign419.map (fun r => r.val.cell) := by decide +kernel
theorem sign420_rows : RootBands.Band420.sheet.rows = sign420.map (fun r => r.val.cell) := by decide +kernel
theorem sign421_rows : RootBands.Band421.sheet.rows = sign421.map (fun r => r.val.cell) := by decide +kernel
theorem sign422_rows : RootBands.Band422.sheet.rows = sign422.map (fun r => r.val.cell) := by decide +kernel
theorem sign423_rows : RootBands.Band423.sheet.rows = sign423.map (fun r => r.val.cell) := by decide +kernel
theorem sign424_rows : RootBands.Band424.sheet.rows = sign424.map (fun r => r.val.cell) := by decide +kernel
theorem sign425_rows : RootBands.Band425.sheet.rows = sign425.map (fun r => r.val.cell) := by decide +kernel
theorem sign426_rows : RootBands.Band426.sheet.rows = sign426.map (fun r => r.val.cell) := by decide +kernel
theorem sign427_rows : RootBands.Band427.sheet.rows = sign427.map (fun r => r.val.cell) := by decide +kernel
theorem sign428_rows : RootBands.Band428.sheet.rows = sign428.map (fun r => r.val.cell) := by decide +kernel
theorem sign429_rows : RootBands.Band429.sheet.rows = sign429.map (fun r => r.val.cell) := by decide +kernel
theorem sign430_rows : RootBands.Band430.sheet.rows = sign430.map (fun r => r.val.cell) := by decide +kernel
theorem sign431_rows : RootBands.Band431.sheet.rows = sign431.map (fun r => r.val.cell) := by decide +kernel
theorem sign432_rows : RootBands.Band432.sheet.rows = sign432.map (fun r => r.val.cell) := by decide +kernel
theorem sign433_rows : RootBands.Band433.sheet.rows = sign433.map (fun r => r.val.cell) := by decide +kernel
theorem sign434_rows : RootBands.Band434.sheet.rows = sign434.map (fun r => r.val.cell) := by decide +kernel
theorem sign435_rows : RootBands.Band435.sheet.rows = sign435.map (fun r => r.val.cell) := by decide +kernel
theorem sign436_rows : RootBands.Band436.sheet.rows = sign436.map (fun r => r.val.cell) := by decide +kernel
theorem sign437_rows : RootBands.Band437.sheet.rows = sign437.map (fun r => r.val.cell) := by decide +kernel
theorem sign438_rows : RootBands.Band438.sheet.rows = sign438.map (fun r => r.val.cell) := by decide +kernel
theorem sign439_rows : RootBands.Band439.sheet.rows = sign439.map (fun r => r.val.cell) := by decide +kernel
theorem sign440_rows : RootBands.Band440.sheet.rows = sign440.map (fun r => r.val.cell) := by decide +kernel
theorem sign441_rows : RootBands.Band441.sheet.rows = sign441.map (fun r => r.val.cell) := by decide +kernel
theorem sign442_rows : RootBands.Band442.sheet.rows = sign442.map (fun r => r.val.cell) := by decide +kernel
theorem sign443_rows : RootBands.Band443.sheet.rows = sign443.map (fun r => r.val.cell) := by decide +kernel
theorem sign444_rows : RootBands.Band444.sheet.rows = sign444.map (fun r => r.val.cell) := by decide +kernel
theorem sign445_rows : RootBands.Band445.sheet.rows = sign445.map (fun r => r.val.cell) := by decide +kernel
theorem sign446_rows : RootBands.Band446.sheet.rows = sign446.map (fun r => r.val.cell) := by decide +kernel
theorem sign447_rows : RootBands.Band447.sheet.rows = sign447.map (fun r => r.val.cell) := by decide +kernel
theorem band13_rows : RootBands.plan13.rows = band13.map (fun r => r.val.cell) := by
  change [RootBands.Band416.sheet.rows,RootBands.Band417.sheet.rows,RootBands.Band418.sheet.rows,RootBands.Band419.sheet.rows,RootBands.Band420.sheet.rows,RootBands.Band421.sheet.rows,RootBands.Band422.sheet.rows,RootBands.Band423.sheet.rows,RootBands.Band424.sheet.rows,RootBands.Band425.sheet.rows,RootBands.Band426.sheet.rows,RootBands.Band427.sheet.rows,RootBands.Band428.sheet.rows,RootBands.Band429.sheet.rows,RootBands.Band430.sheet.rows,RootBands.Band431.sheet.rows,RootBands.Band432.sheet.rows,RootBands.Band433.sheet.rows,RootBands.Band434.sheet.rows,RootBands.Band435.sheet.rows,RootBands.Band436.sheet.rows,RootBands.Band437.sheet.rows,RootBands.Band438.sheet.rows,RootBands.Band439.sheet.rows,RootBands.Band440.sheet.rows,RootBands.Band441.sheet.rows,RootBands.Band442.sheet.rows,RootBands.Band443.sheet.rows,RootBands.Band444.sheet.rows,RootBands.Band445.sheet.rows,RootBands.Band446.sheet.rows,RootBands.Band447.sheet.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign416_rows (congrArg₂ List.cons sign417_rows (congrArg₂ List.cons sign418_rows (congrArg₂ List.cons sign419_rows (congrArg₂ List.cons sign420_rows (congrArg₂ List.cons sign421_rows (congrArg₂ List.cons sign422_rows (congrArg₂ List.cons sign423_rows (congrArg₂ List.cons sign424_rows (congrArg₂ List.cons sign425_rows (congrArg₂ List.cons sign426_rows (congrArg₂ List.cons sign427_rows (congrArg₂ List.cons sign428_rows (congrArg₂ List.cons sign429_rows (congrArg₂ List.cons sign430_rows (congrArg₂ List.cons sign431_rows (congrArg₂ List.cons sign432_rows (congrArg₂ List.cons sign433_rows (congrArg₂ List.cons sign434_rows (congrArg₂ List.cons sign435_rows (congrArg₂ List.cons sign436_rows (congrArg₂ List.cons sign437_rows (congrArg₂ List.cons sign438_rows (congrArg₂ List.cons sign439_rows (congrArg₂ List.cons sign440_rows (congrArg₂ List.cons sign441_rows (congrArg₂ List.cons sign442_rows (congrArg₂ List.cons sign443_rows (congrArg₂ List.cons sign444_rows (congrArg₂ List.cons sign445_rows (congrArg₂ List.cons sign446_rows (congrArg₂ List.cons sign447_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band13,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
