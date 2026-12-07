module

public import UniformTail.Windows.Band12
public import UniformTail.RootBands.Plan12

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sign384_rows : RootBands.Band384.sheet.rows = sign384.map (fun r => r.val.cell) := by decide +kernel
theorem sign385_rows : RootBands.Band385.sheet.rows = sign385.map (fun r => r.val.cell) := by decide +kernel
theorem sign386_rows : RootBands.Band386.sheet.rows = sign386.map (fun r => r.val.cell) := by decide +kernel
theorem sign387_rows : RootBands.Band387.sheet.rows = sign387.map (fun r => r.val.cell) := by decide +kernel
theorem sign388_rows : RootBands.Band388.sheet.rows = sign388.map (fun r => r.val.cell) := by decide +kernel
theorem sign389_rows : RootBands.Band389.sheet.rows = sign389.map (fun r => r.val.cell) := by decide +kernel
theorem sign390_rows : RootBands.Band390.sheet.rows = sign390.map (fun r => r.val.cell) := by decide +kernel
theorem sign391_rows : RootBands.Band391.sheet.rows = sign391.map (fun r => r.val.cell) := by decide +kernel
theorem sign392_rows : RootBands.Band392.sheet.rows = sign392.map (fun r => r.val.cell) := by decide +kernel
theorem sign393_rows : RootBands.Band393.sheet.rows = sign393.map (fun r => r.val.cell) := by decide +kernel
theorem sign394_rows : RootBands.Band394.sheet.rows = sign394.map (fun r => r.val.cell) := by decide +kernel
theorem sign395_rows : RootBands.Band395.sheet.rows = sign395.map (fun r => r.val.cell) := by decide +kernel
theorem sign396_rows : RootBands.Band396.sheet.rows = sign396.map (fun r => r.val.cell) := by decide +kernel
theorem sign397_rows : RootBands.Band397.sheet.rows = sign397.map (fun r => r.val.cell) := by decide +kernel
theorem sign398_rows : RootBands.Band398.sheet.rows = sign398.map (fun r => r.val.cell) := by decide +kernel
theorem sign399_rows : RootBands.Band399.sheet.rows = sign399.map (fun r => r.val.cell) := by decide +kernel
theorem sign400_rows : RootBands.Band400.sheet.rows = sign400.map (fun r => r.val.cell) := by decide +kernel
theorem sign401_rows : RootBands.Band401.sheet.rows = sign401.map (fun r => r.val.cell) := by decide +kernel
theorem sign402_rows : RootBands.Band402.sheet.rows = sign402.map (fun r => r.val.cell) := by decide +kernel
theorem sign403_rows : RootBands.Band403.sheet.rows = sign403.map (fun r => r.val.cell) := by decide +kernel
theorem sign404_rows : RootBands.Band404.sheet.rows = sign404.map (fun r => r.val.cell) := by decide +kernel
theorem sign405_rows : RootBands.Band405.sheet.rows = sign405.map (fun r => r.val.cell) := by decide +kernel
theorem sign406_rows : RootBands.Band406.sheet.rows = sign406.map (fun r => r.val.cell) := by decide +kernel
theorem sign407_rows : RootBands.Band407.sheet.rows = sign407.map (fun r => r.val.cell) := by decide +kernel
theorem sign408_rows : RootBands.Band408.sheet.rows = sign408.map (fun r => r.val.cell) := by decide +kernel
theorem sign409_rows : RootBands.Band409.sheet.rows = sign409.map (fun r => r.val.cell) := by decide +kernel
theorem sign410_rows : RootBands.Band410.sheet.rows = sign410.map (fun r => r.val.cell) := by decide +kernel
theorem sign411_rows : RootBands.Band411.sheet.rows = sign411.map (fun r => r.val.cell) := by decide +kernel
theorem sign412_rows : RootBands.Band412.sheet.rows = sign412.map (fun r => r.val.cell) := by decide +kernel
theorem sign413_rows : RootBands.Band413.sheet.rows = sign413.map (fun r => r.val.cell) := by decide +kernel
theorem sign414_rows : RootBands.Band414.sheet.rows = sign414.map (fun r => r.val.cell) := by decide +kernel
theorem sign415_rows : RootBands.Band415.sheet.rows = sign415.map (fun r => r.val.cell) := by decide +kernel
theorem band12_rows : RootBands.plan12.rows = band12.map (fun r => r.val.cell) := by
  change [RootBands.Band384.sheet.rows,RootBands.Band385.sheet.rows,RootBands.Band386.sheet.rows,RootBands.Band387.sheet.rows,RootBands.Band388.sheet.rows,RootBands.Band389.sheet.rows,RootBands.Band390.sheet.rows,RootBands.Band391.sheet.rows,RootBands.Band392.sheet.rows,RootBands.Band393.sheet.rows,RootBands.Band394.sheet.rows,RootBands.Band395.sheet.rows,RootBands.Band396.sheet.rows,RootBands.Band397.sheet.rows,RootBands.Band398.sheet.rows,RootBands.Band399.sheet.rows,RootBands.Band400.sheet.rows,RootBands.Band401.sheet.rows,RootBands.Band402.sheet.rows,RootBands.Band403.sheet.rows,RootBands.Band404.sheet.rows,RootBands.Band405.sheet.rows,RootBands.Band406.sheet.rows,RootBands.Band407.sheet.rows,RootBands.Band408.sheet.rows,RootBands.Band409.sheet.rows,RootBands.Band410.sheet.rows,RootBands.Band411.sheet.rows,RootBands.Band412.sheet.rows,RootBands.Band413.sheet.rows,RootBands.Band414.sheet.rows,RootBands.Band415.sheet.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign384_rows (congrArg₂ List.cons sign385_rows (congrArg₂ List.cons sign386_rows (congrArg₂ List.cons sign387_rows (congrArg₂ List.cons sign388_rows (congrArg₂ List.cons sign389_rows (congrArg₂ List.cons sign390_rows (congrArg₂ List.cons sign391_rows (congrArg₂ List.cons sign392_rows (congrArg₂ List.cons sign393_rows (congrArg₂ List.cons sign394_rows (congrArg₂ List.cons sign395_rows (congrArg₂ List.cons sign396_rows (congrArg₂ List.cons sign397_rows (congrArg₂ List.cons sign398_rows (congrArg₂ List.cons sign399_rows (congrArg₂ List.cons sign400_rows (congrArg₂ List.cons sign401_rows (congrArg₂ List.cons sign402_rows (congrArg₂ List.cons sign403_rows (congrArg₂ List.cons sign404_rows (congrArg₂ List.cons sign405_rows (congrArg₂ List.cons sign406_rows (congrArg₂ List.cons sign407_rows (congrArg₂ List.cons sign408_rows (congrArg₂ List.cons sign409_rows (congrArg₂ List.cons sign410_rows (congrArg₂ List.cons sign411_rows (congrArg₂ List.cons sign412_rows (congrArg₂ List.cons sign413_rows (congrArg₂ List.cons sign414_rows (congrArg₂ List.cons sign415_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band12,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
