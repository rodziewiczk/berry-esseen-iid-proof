module

public import UniformTail.Windows.Band10
public import UniformTail.RootBands.Plan10

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sign320_rows : RootBands.Band320.sheet.rows = sign320.map (fun r => r.val.cell) := by decide +kernel
theorem sign321_rows : RootBands.Band321.sheet.rows = sign321.map (fun r => r.val.cell) := by decide +kernel
theorem sign322_rows : RootBands.Band322.sheet.rows = sign322.map (fun r => r.val.cell) := by decide +kernel
theorem sign323_rows : RootBands.Band323.sheet.rows = sign323.map (fun r => r.val.cell) := by decide +kernel
theorem sign324_rows : RootBands.Band324.sheet.rows = sign324.map (fun r => r.val.cell) := by decide +kernel
theorem sign325_rows : RootBands.Band325.sheet.rows = sign325.map (fun r => r.val.cell) := by decide +kernel
theorem sign326_rows : RootBands.Band326.sheet.rows = sign326.map (fun r => r.val.cell) := by decide +kernel
theorem sign327_rows : RootBands.Band327.sheet.rows = sign327.map (fun r => r.val.cell) := by decide +kernel
theorem sign328_rows : RootBands.Band328.sheet.rows = sign328.map (fun r => r.val.cell) := by decide +kernel
theorem sign329_rows : RootBands.Band329.sheet.rows = sign329.map (fun r => r.val.cell) := by decide +kernel
theorem sign330_rows : RootBands.Band330.sheet.rows = sign330.map (fun r => r.val.cell) := by decide +kernel
theorem sign331_rows : RootBands.Band331.sheet.rows = sign331.map (fun r => r.val.cell) := by decide +kernel
theorem sign332_rows : RootBands.Band332.sheet.rows = sign332.map (fun r => r.val.cell) := by decide +kernel
theorem sign333_rows : RootBands.Band333.sheet.rows = sign333.map (fun r => r.val.cell) := by decide +kernel
theorem sign334_rows : RootBands.Band334.sheet.rows = sign334.map (fun r => r.val.cell) := by decide +kernel
theorem sign335_rows : RootBands.Band335.sheet.rows = sign335.map (fun r => r.val.cell) := by decide +kernel
theorem sign336_rows : RootBands.Band336.sheet.rows = sign336.map (fun r => r.val.cell) := by decide +kernel
theorem sign337_rows : RootBands.Band337.sheet.rows = sign337.map (fun r => r.val.cell) := by decide +kernel
theorem sign338_rows : RootBands.Band338.sheet.rows = sign338.map (fun r => r.val.cell) := by decide +kernel
theorem sign339_rows : RootBands.Band339.sheet.rows = sign339.map (fun r => r.val.cell) := by decide +kernel
theorem sign340_rows : RootBands.Band340.sheet.rows = sign340.map (fun r => r.val.cell) := by decide +kernel
theorem sign341_rows : RootBands.Band341.sheet.rows = sign341.map (fun r => r.val.cell) := by decide +kernel
theorem sign342_rows : RootBands.Band342.sheet.rows = sign342.map (fun r => r.val.cell) := by decide +kernel
theorem sign343_rows : RootBands.Band343.sheet.rows = sign343.map (fun r => r.val.cell) := by decide +kernel
theorem sign344_rows : RootBands.Band344.sheet.rows = sign344.map (fun r => r.val.cell) := by decide +kernel
theorem sign345_rows : RootBands.Band345.sheet.rows = sign345.map (fun r => r.val.cell) := by decide +kernel
theorem sign346_rows : RootBands.Band346.sheet.rows = sign346.map (fun r => r.val.cell) := by decide +kernel
theorem sign347_rows : RootBands.Band347.sheet.rows = sign347.map (fun r => r.val.cell) := by decide +kernel
theorem sign348_rows : RootBands.Band348.sheet.rows = sign348.map (fun r => r.val.cell) := by decide +kernel
theorem sign349_rows : RootBands.Band349.sheet.rows = sign349.map (fun r => r.val.cell) := by decide +kernel
theorem sign350_rows : RootBands.Band350.sheet.rows = sign350.map (fun r => r.val.cell) := by decide +kernel
theorem sign351_rows : RootBands.Band351.sheet.rows = sign351.map (fun r => r.val.cell) := by decide +kernel
theorem band10_rows : RootBands.plan10.rows = band10.map (fun r => r.val.cell) := by
  change [RootBands.Band320.sheet.rows,RootBands.Band321.sheet.rows,RootBands.Band322.sheet.rows,RootBands.Band323.sheet.rows,RootBands.Band324.sheet.rows,RootBands.Band325.sheet.rows,RootBands.Band326.sheet.rows,RootBands.Band327.sheet.rows,RootBands.Band328.sheet.rows,RootBands.Band329.sheet.rows,RootBands.Band330.sheet.rows,RootBands.Band331.sheet.rows,RootBands.Band332.sheet.rows,RootBands.Band333.sheet.rows,RootBands.Band334.sheet.rows,RootBands.Band335.sheet.rows,RootBands.Band336.sheet.rows,RootBands.Band337.sheet.rows,RootBands.Band338.sheet.rows,RootBands.Band339.sheet.rows,RootBands.Band340.sheet.rows,RootBands.Band341.sheet.rows,RootBands.Band342.sheet.rows,RootBands.Band343.sheet.rows,RootBands.Band344.sheet.rows,RootBands.Band345.sheet.rows,RootBands.Band346.sheet.rows,RootBands.Band347.sheet.rows,RootBands.Band348.sheet.rows,RootBands.Band349.sheet.rows,RootBands.Band350.sheet.rows,RootBands.Band351.sheet.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign320_rows (congrArg₂ List.cons sign321_rows (congrArg₂ List.cons sign322_rows (congrArg₂ List.cons sign323_rows (congrArg₂ List.cons sign324_rows (congrArg₂ List.cons sign325_rows (congrArg₂ List.cons sign326_rows (congrArg₂ List.cons sign327_rows (congrArg₂ List.cons sign328_rows (congrArg₂ List.cons sign329_rows (congrArg₂ List.cons sign330_rows (congrArg₂ List.cons sign331_rows (congrArg₂ List.cons sign332_rows (congrArg₂ List.cons sign333_rows (congrArg₂ List.cons sign334_rows (congrArg₂ List.cons sign335_rows (congrArg₂ List.cons sign336_rows (congrArg₂ List.cons sign337_rows (congrArg₂ List.cons sign338_rows (congrArg₂ List.cons sign339_rows (congrArg₂ List.cons sign340_rows (congrArg₂ List.cons sign341_rows (congrArg₂ List.cons sign342_rows (congrArg₂ List.cons sign343_rows (congrArg₂ List.cons sign344_rows (congrArg₂ List.cons sign345_rows (congrArg₂ List.cons sign346_rows (congrArg₂ List.cons sign347_rows (congrArg₂ List.cons sign348_rows (congrArg₂ List.cons sign349_rows (congrArg₂ List.cons sign350_rows (congrArg₂ List.cons sign351_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band10,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
