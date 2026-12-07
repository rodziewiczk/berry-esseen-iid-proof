module

public import UniformTail.Windows.Band06
public import UniformTail.RootBands.Plan06

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sign192_rows : RootBands.Band192.sheet.rows = sign192.map (fun r => r.val.cell) := by decide +kernel
theorem sign193_rows : RootBands.Band193.sheet.rows = sign193.map (fun r => r.val.cell) := by decide +kernel
theorem sign194_rows : RootBands.Band194.sheet.rows = sign194.map (fun r => r.val.cell) := by decide +kernel
theorem sign195_rows : RootBands.Band195.sheet.rows = sign195.map (fun r => r.val.cell) := by decide +kernel
theorem sign196_rows : RootBands.Band196.sheet.rows = sign196.map (fun r => r.val.cell) := by decide +kernel
theorem sign197_rows : RootBands.Band197.sheet.rows = sign197.map (fun r => r.val.cell) := by decide +kernel
theorem sign198_rows : RootBands.Band198.sheet.rows = sign198.map (fun r => r.val.cell) := by decide +kernel
theorem sign199_rows : RootBands.Band199.sheet.rows = sign199.map (fun r => r.val.cell) := by decide +kernel
theorem sign200_rows : RootBands.Band200.sheet.rows = sign200.map (fun r => r.val.cell) := by decide +kernel
theorem sign201_rows : RootBands.Band201.sheet.rows = sign201.map (fun r => r.val.cell) := by decide +kernel
theorem sign202_rows : RootBands.Band202.sheet.rows = sign202.map (fun r => r.val.cell) := by decide +kernel
theorem sign203_rows : RootBands.Band203.sheet.rows = sign203.map (fun r => r.val.cell) := by decide +kernel
theorem sign204_rows : RootBands.Band204.sheet.rows = sign204.map (fun r => r.val.cell) := by decide +kernel
theorem sign205_rows : RootBands.Band205.sheet.rows = sign205.map (fun r => r.val.cell) := by decide +kernel
theorem sign206_rows : RootBands.Band206.sheet.rows = sign206.map (fun r => r.val.cell) := by decide +kernel
theorem sign207_rows : RootBands.Band207.sheet.rows = sign207.map (fun r => r.val.cell) := by decide +kernel
theorem sign208_rows : RootBands.Band208.sheet.rows = sign208.map (fun r => r.val.cell) := by decide +kernel
theorem sign209_rows : RootBands.Band209.sheet.rows = sign209.map (fun r => r.val.cell) := by decide +kernel
theorem sign210_rows : RootBands.Band210.sheet.rows = sign210.map (fun r => r.val.cell) := by decide +kernel
theorem sign211_rows : RootBands.Band211.sheet.rows = sign211.map (fun r => r.val.cell) := by decide +kernel
theorem sign212_rows : RootBands.Band212.sheet.rows = sign212.map (fun r => r.val.cell) := by decide +kernel
theorem sign213_rows : RootBands.Band213.sheet.rows = sign213.map (fun r => r.val.cell) := by decide +kernel
theorem sign214_rows : RootBands.Band214.sheet.rows = sign214.map (fun r => r.val.cell) := by decide +kernel
theorem sign215_rows : RootBands.Band215.sheet.rows = sign215.map (fun r => r.val.cell) := by decide +kernel
theorem sign216_rows : RootBands.Band216.sheet.rows = sign216.map (fun r => r.val.cell) := by decide +kernel
theorem sign217_rows : RootBands.Band217.sheet.rows = sign217.map (fun r => r.val.cell) := by decide +kernel
theorem sign218_rows : RootBands.Band218.sheet.rows = sign218.map (fun r => r.val.cell) := by decide +kernel
theorem sign219_rows : RootBands.Band219.sheet.rows = sign219.map (fun r => r.val.cell) := by decide +kernel
theorem sign220_rows : RootBands.Band220.sheet.rows = sign220.map (fun r => r.val.cell) := by decide +kernel
theorem sign221_rows : RootBands.Band221.sheet.rows = sign221.map (fun r => r.val.cell) := by decide +kernel
theorem sign222_rows : RootBands.Band222.sheet.rows = sign222.map (fun r => r.val.cell) := by decide +kernel
theorem sign223_rows : RootBands.Band223.sheet.rows = sign223.map (fun r => r.val.cell) := by decide +kernel
theorem band06_rows : RootBands.plan06.rows = band06.map (fun r => r.val.cell) := by
  change [RootBands.Band192.sheet.rows,RootBands.Band193.sheet.rows,RootBands.Band194.sheet.rows,RootBands.Band195.sheet.rows,RootBands.Band196.sheet.rows,RootBands.Band197.sheet.rows,RootBands.Band198.sheet.rows,RootBands.Band199.sheet.rows,RootBands.Band200.sheet.rows,RootBands.Band201.sheet.rows,RootBands.Band202.sheet.rows,RootBands.Band203.sheet.rows,RootBands.Band204.sheet.rows,RootBands.Band205.sheet.rows,RootBands.Band206.sheet.rows,RootBands.Band207.sheet.rows,RootBands.Band208.sheet.rows,RootBands.Band209.sheet.rows,RootBands.Band210.sheet.rows,RootBands.Band211.sheet.rows,RootBands.Band212.sheet.rows,RootBands.Band213.sheet.rows,RootBands.Band214.sheet.rows,RootBands.Band215.sheet.rows,RootBands.Band216.sheet.rows,RootBands.Band217.sheet.rows,RootBands.Band218.sheet.rows,RootBands.Band219.sheet.rows,RootBands.Band220.sheet.rows,RootBands.Band221.sheet.rows,RootBands.Band222.sheet.rows,RootBands.Band223.sheet.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign192_rows (congrArg₂ List.cons sign193_rows (congrArg₂ List.cons sign194_rows (congrArg₂ List.cons sign195_rows (congrArg₂ List.cons sign196_rows (congrArg₂ List.cons sign197_rows (congrArg₂ List.cons sign198_rows (congrArg₂ List.cons sign199_rows (congrArg₂ List.cons sign200_rows (congrArg₂ List.cons sign201_rows (congrArg₂ List.cons sign202_rows (congrArg₂ List.cons sign203_rows (congrArg₂ List.cons sign204_rows (congrArg₂ List.cons sign205_rows (congrArg₂ List.cons sign206_rows (congrArg₂ List.cons sign207_rows (congrArg₂ List.cons sign208_rows (congrArg₂ List.cons sign209_rows (congrArg₂ List.cons sign210_rows (congrArg₂ List.cons sign211_rows (congrArg₂ List.cons sign212_rows (congrArg₂ List.cons sign213_rows (congrArg₂ List.cons sign214_rows (congrArg₂ List.cons sign215_rows (congrArg₂ List.cons sign216_rows (congrArg₂ List.cons sign217_rows (congrArg₂ List.cons sign218_rows (congrArg₂ List.cons sign219_rows (congrArg₂ List.cons sign220_rows (congrArg₂ List.cons sign221_rows (congrArg₂ List.cons sign222_rows (congrArg₂ List.cons sign223_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band06,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
