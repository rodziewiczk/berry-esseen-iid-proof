module

public import UniformTail.Windows.Band02
public import UniformTail.RootBands.Plan02

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sign064_rows : RootBands.Band064.sheet.rows = sign064.map (fun r => r.val.cell) := by decide +kernel
theorem sign065_rows : RootBands.Band065.sheet.rows = sign065.map (fun r => r.val.cell) := by decide +kernel
theorem sign066_rows : RootBands.Band066.sheet.rows = sign066.map (fun r => r.val.cell) := by decide +kernel
theorem sign067_rows : RootBands.Band067.sheet.rows = sign067.map (fun r => r.val.cell) := by decide +kernel
theorem sign068_rows : RootBands.Band068.sheet.rows = sign068.map (fun r => r.val.cell) := by decide +kernel
theorem sign069_rows : RootBands.Band069.sheet.rows = sign069.map (fun r => r.val.cell) := by decide +kernel
theorem sign070_rows : RootBands.Band070.sheet.rows = sign070.map (fun r => r.val.cell) := by decide +kernel
theorem sign071_rows : RootBands.Band071.sheet.rows = sign071.map (fun r => r.val.cell) := by decide +kernel
theorem sign072_rows : RootBands.Band072.sheet.rows = sign072.map (fun r => r.val.cell) := by decide +kernel
theorem sign073_rows : RootBands.Band073.sheet.rows = sign073.map (fun r => r.val.cell) := by decide +kernel
theorem sign074_rows : RootBands.Band074.sheet.rows = sign074.map (fun r => r.val.cell) := by decide +kernel
theorem sign075_rows : RootBands.Band075.sheet.rows = sign075.map (fun r => r.val.cell) := by decide +kernel
theorem sign076_rows : RootBands.Band076.sheet.rows = sign076.map (fun r => r.val.cell) := by decide +kernel
theorem sign077_rows : RootBands.Band077.sheet.rows = sign077.map (fun r => r.val.cell) := by decide +kernel
theorem sign078_rows : RootBands.Band078.sheet.rows = sign078.map (fun r => r.val.cell) := by decide +kernel
theorem sign079_rows : RootBands.Band079.sheet.rows = sign079.map (fun r => r.val.cell) := by decide +kernel
theorem sign080_rows : RootBands.Band080.sheet.rows = sign080.map (fun r => r.val.cell) := by decide +kernel
theorem sign081_rows : RootBands.Band081.sheet.rows = sign081.map (fun r => r.val.cell) := by decide +kernel
theorem sign082_rows : RootBands.Band082.sheet.rows = sign082.map (fun r => r.val.cell) := by decide +kernel
theorem sign083_rows : RootBands.Band083.sheet.rows = sign083.map (fun r => r.val.cell) := by decide +kernel
theorem sign084_rows : RootBands.Band084.sheet.rows = sign084.map (fun r => r.val.cell) := by decide +kernel
theorem sign085_rows : RootBands.Band085.sheet.rows = sign085.map (fun r => r.val.cell) := by decide +kernel
theorem sign086_rows : RootBands.Band086.sheet.rows = sign086.map (fun r => r.val.cell) := by decide +kernel
theorem sign087_rows : RootBands.Band087.sheet.rows = sign087.map (fun r => r.val.cell) := by decide +kernel
theorem sign088_rows : RootBands.Band088.sheet.rows = sign088.map (fun r => r.val.cell) := by decide +kernel
theorem sign089_rows : RootBands.Band089.sheet.rows = sign089.map (fun r => r.val.cell) := by decide +kernel
theorem sign090_rows : RootBands.Band090.sheet.rows = sign090.map (fun r => r.val.cell) := by decide +kernel
theorem sign091_rows : RootBands.Band091.sheet.rows = sign091.map (fun r => r.val.cell) := by decide +kernel
theorem sign092_rows : RootBands.Band092.sheet.rows = sign092.map (fun r => r.val.cell) := by decide +kernel
theorem sign093_rows : RootBands.Band093.sheet.rows = sign093.map (fun r => r.val.cell) := by decide +kernel
theorem sign094_rows : RootBands.Band094.sheet.rows = sign094.map (fun r => r.val.cell) := by decide +kernel
theorem sign095_rows : RootBands.Band095.sheet.rows = sign095.map (fun r => r.val.cell) := by decide +kernel
theorem band02_rows : RootBands.plan02.rows = band02.map (fun r => r.val.cell) := by
  change [RootBands.Band064.sheet.rows,RootBands.Band065.sheet.rows,RootBands.Band066.sheet.rows,RootBands.Band067.sheet.rows,RootBands.Band068.sheet.rows,RootBands.Band069.sheet.rows,RootBands.Band070.sheet.rows,RootBands.Band071.sheet.rows,RootBands.Band072.sheet.rows,RootBands.Band073.sheet.rows,RootBands.Band074.sheet.rows,RootBands.Band075.sheet.rows,RootBands.Band076.sheet.rows,RootBands.Band077.sheet.rows,RootBands.Band078.sheet.rows,RootBands.Band079.sheet.rows,RootBands.Band080.sheet.rows,RootBands.Band081.sheet.rows,RootBands.Band082.sheet.rows,RootBands.Band083.sheet.rows,RootBands.Band084.sheet.rows,RootBands.Band085.sheet.rows,RootBands.Band086.sheet.rows,RootBands.Band087.sheet.rows,RootBands.Band088.sheet.rows,RootBands.Band089.sheet.rows,RootBands.Band090.sheet.rows,RootBands.Band091.sheet.rows,RootBands.Band092.sheet.rows,RootBands.Band093.sheet.rows,RootBands.Band094.sheet.rows,RootBands.Band095.sheet.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign064_rows (congrArg₂ List.cons sign065_rows (congrArg₂ List.cons sign066_rows (congrArg₂ List.cons sign067_rows (congrArg₂ List.cons sign068_rows (congrArg₂ List.cons sign069_rows (congrArg₂ List.cons sign070_rows (congrArg₂ List.cons sign071_rows (congrArg₂ List.cons sign072_rows (congrArg₂ List.cons sign073_rows (congrArg₂ List.cons sign074_rows (congrArg₂ List.cons sign075_rows (congrArg₂ List.cons sign076_rows (congrArg₂ List.cons sign077_rows (congrArg₂ List.cons sign078_rows (congrArg₂ List.cons sign079_rows (congrArg₂ List.cons sign080_rows (congrArg₂ List.cons sign081_rows (congrArg₂ List.cons sign082_rows (congrArg₂ List.cons sign083_rows (congrArg₂ List.cons sign084_rows (congrArg₂ List.cons sign085_rows (congrArg₂ List.cons sign086_rows (congrArg₂ List.cons sign087_rows (congrArg₂ List.cons sign088_rows (congrArg₂ List.cons sign089_rows (congrArg₂ List.cons sign090_rows (congrArg₂ List.cons sign091_rows (congrArg₂ List.cons sign092_rows (congrArg₂ List.cons sign093_rows (congrArg₂ List.cons sign094_rows (congrArg₂ List.cons sign095_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band02,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
