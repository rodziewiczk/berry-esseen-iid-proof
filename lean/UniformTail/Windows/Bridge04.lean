module

public import UniformTail.Windows.Band04
public import UniformTail.RootBands.Plan04

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sign128_rows : RootBands.Band128.sheet.rows = sign128.map (fun r => r.val.cell) := by decide +kernel
theorem sign129_rows : RootBands.Band129.sheet.rows = sign129.map (fun r => r.val.cell) := by decide +kernel
theorem sign130_rows : RootBands.Band130.sheet.rows = sign130.map (fun r => r.val.cell) := by decide +kernel
theorem sign131_rows : RootBands.Band131.sheet.rows = sign131.map (fun r => r.val.cell) := by decide +kernel
theorem sign132_rows : RootBands.Band132.sheet.rows = sign132.map (fun r => r.val.cell) := by decide +kernel
theorem sign133_rows : RootBands.Band133.sheet.rows = sign133.map (fun r => r.val.cell) := by decide +kernel
theorem sign134_rows : RootBands.Band134.sheet.rows = sign134.map (fun r => r.val.cell) := by decide +kernel
theorem sign135_rows : RootBands.Band135.sheet.rows = sign135.map (fun r => r.val.cell) := by decide +kernel
theorem sign136_rows : RootBands.Band136.sheet.rows = sign136.map (fun r => r.val.cell) := by decide +kernel
theorem sign137_rows : RootBands.Band137.sheet.rows = sign137.map (fun r => r.val.cell) := by decide +kernel
theorem sign138_rows : RootBands.Band138.sheet.rows = sign138.map (fun r => r.val.cell) := by decide +kernel
theorem sign139_rows : RootBands.Band139.sheet.rows = sign139.map (fun r => r.val.cell) := by decide +kernel
theorem sign140_rows : RootBands.Band140.sheet.rows = sign140.map (fun r => r.val.cell) := by decide +kernel
theorem sign141_rows : RootBands.Band141.sheet.rows = sign141.map (fun r => r.val.cell) := by decide +kernel
theorem sign142_rows : RootBands.Band142.sheet.rows = sign142.map (fun r => r.val.cell) := by decide +kernel
theorem sign143_rows : RootBands.Band143.sheet.rows = sign143.map (fun r => r.val.cell) := by decide +kernel
theorem sign144_rows : RootBands.Band144.sheet.rows = sign144.map (fun r => r.val.cell) := by decide +kernel
theorem sign145_rows : RootBands.Band145.sheet.rows = sign145.map (fun r => r.val.cell) := by decide +kernel
theorem sign146_rows : RootBands.Band146.sheet.rows = sign146.map (fun r => r.val.cell) := by decide +kernel
theorem sign147_rows : RootBands.Band147.sheet.rows = sign147.map (fun r => r.val.cell) := by decide +kernel
theorem sign148_rows : RootBands.Band148.sheet.rows = sign148.map (fun r => r.val.cell) := by decide +kernel
theorem sign149_rows : RootBands.Band149.sheet.rows = sign149.map (fun r => r.val.cell) := by decide +kernel
theorem sign150_rows : RootBands.Band150.sheet.rows = sign150.map (fun r => r.val.cell) := by decide +kernel
theorem sign151_rows : RootBands.Band151.sheet.rows = sign151.map (fun r => r.val.cell) := by decide +kernel
theorem sign152_rows : RootBands.Band152.sheet.rows = sign152.map (fun r => r.val.cell) := by decide +kernel
theorem sign153_rows : RootBands.Band153.sheet.rows = sign153.map (fun r => r.val.cell) := by decide +kernel
theorem sign154_rows : RootBands.Band154.sheet.rows = sign154.map (fun r => r.val.cell) := by decide +kernel
theorem sign155_rows : RootBands.Band155.sheet.rows = sign155.map (fun r => r.val.cell) := by decide +kernel
theorem sign156_rows : RootBands.Band156.sheet.rows = sign156.map (fun r => r.val.cell) := by decide +kernel
theorem sign157_rows : RootBands.Band157.sheet.rows = sign157.map (fun r => r.val.cell) := by decide +kernel
theorem sign158_rows : RootBands.Band158.sheet.rows = sign158.map (fun r => r.val.cell) := by decide +kernel
theorem sign159_rows : RootBands.Band159.sheet.rows = sign159.map (fun r => r.val.cell) := by decide +kernel
theorem band04_rows : RootBands.plan04.rows = band04.map (fun r => r.val.cell) := by
  change [RootBands.Band128.sheet.rows,RootBands.Band129.sheet.rows,RootBands.Band130.sheet.rows,RootBands.Band131.sheet.rows,RootBands.Band132.sheet.rows,RootBands.Band133.sheet.rows,RootBands.Band134.sheet.rows,RootBands.Band135.sheet.rows,RootBands.Band136.sheet.rows,RootBands.Band137.sheet.rows,RootBands.Band138.sheet.rows,RootBands.Band139.sheet.rows,RootBands.Band140.sheet.rows,RootBands.Band141.sheet.rows,RootBands.Band142.sheet.rows,RootBands.Band143.sheet.rows,RootBands.Band144.sheet.rows,RootBands.Band145.sheet.rows,RootBands.Band146.sheet.rows,RootBands.Band147.sheet.rows,RootBands.Band148.sheet.rows,RootBands.Band149.sheet.rows,RootBands.Band150.sheet.rows,RootBands.Band151.sheet.rows,RootBands.Band152.sheet.rows,RootBands.Band153.sheet.rows,RootBands.Band154.sheet.rows,RootBands.Band155.sheet.rows,RootBands.Band156.sheet.rows,RootBands.Band157.sheet.rows,RootBands.Band158.sheet.rows,RootBands.Band159.sheet.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign128_rows (congrArg₂ List.cons sign129_rows (congrArg₂ List.cons sign130_rows (congrArg₂ List.cons sign131_rows (congrArg₂ List.cons sign132_rows (congrArg₂ List.cons sign133_rows (congrArg₂ List.cons sign134_rows (congrArg₂ List.cons sign135_rows (congrArg₂ List.cons sign136_rows (congrArg₂ List.cons sign137_rows (congrArg₂ List.cons sign138_rows (congrArg₂ List.cons sign139_rows (congrArg₂ List.cons sign140_rows (congrArg₂ List.cons sign141_rows (congrArg₂ List.cons sign142_rows (congrArg₂ List.cons sign143_rows (congrArg₂ List.cons sign144_rows (congrArg₂ List.cons sign145_rows (congrArg₂ List.cons sign146_rows (congrArg₂ List.cons sign147_rows (congrArg₂ List.cons sign148_rows (congrArg₂ List.cons sign149_rows (congrArg₂ List.cons sign150_rows (congrArg₂ List.cons sign151_rows (congrArg₂ List.cons sign152_rows (congrArg₂ List.cons sign153_rows (congrArg₂ List.cons sign154_rows (congrArg₂ List.cons sign155_rows (congrArg₂ List.cons sign156_rows (congrArg₂ List.cons sign157_rows (congrArg₂ List.cons sign158_rows (congrArg₂ List.cons sign159_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band04,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
