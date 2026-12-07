module

public import UniformTail.Windows.Band11
public import UniformTail.RootBands.Plan11

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sign352_rows : RootBands.Band352.sheet.rows = sign352.map (fun r => r.val.cell) := by decide +kernel
theorem sign353_rows : RootBands.Band353.sheet.rows = sign353.map (fun r => r.val.cell) := by decide +kernel
theorem sign354_rows : RootBands.Band354.sheet.rows = sign354.map (fun r => r.val.cell) := by decide +kernel
theorem sign355_rows : RootBands.Band355.sheet.rows = sign355.map (fun r => r.val.cell) := by decide +kernel
theorem sign356_rows : RootBands.Band356.sheet.rows = sign356.map (fun r => r.val.cell) := by decide +kernel
theorem sign357_rows : RootBands.Band357.sheet.rows = sign357.map (fun r => r.val.cell) := by decide +kernel
theorem sign358_rows : RootBands.Band358.sheet.rows = sign358.map (fun r => r.val.cell) := by decide +kernel
theorem sign359_rows : RootBands.Band359.sheet.rows = sign359.map (fun r => r.val.cell) := by decide +kernel
theorem sign360_rows : RootBands.Band360.sheet.rows = sign360.map (fun r => r.val.cell) := by decide +kernel
theorem sign361_rows : RootBands.Band361.sheet.rows = sign361.map (fun r => r.val.cell) := by decide +kernel
theorem sign362_rows : RootBands.Band362.sheet.rows = sign362.map (fun r => r.val.cell) := by decide +kernel
theorem sign363_rows : RootBands.Band363.sheet.rows = sign363.map (fun r => r.val.cell) := by decide +kernel
theorem sign364_rows : RootBands.Band364.sheet.rows = sign364.map (fun r => r.val.cell) := by decide +kernel
theorem sign365_rows : RootBands.Band365.sheet.rows = sign365.map (fun r => r.val.cell) := by decide +kernel
theorem sign366_rows : RootBands.Band366.sheet.rows = sign366.map (fun r => r.val.cell) := by decide +kernel
theorem sign367_rows : RootBands.Band367.sheet.rows = sign367.map (fun r => r.val.cell) := by decide +kernel
theorem sign368_rows : RootBands.Band368.sheet.rows = sign368.map (fun r => r.val.cell) := by decide +kernel
theorem sign369_rows : RootBands.Band369.sheet.rows = sign369.map (fun r => r.val.cell) := by decide +kernel
theorem sign370_rows : RootBands.Band370.sheet.rows = sign370.map (fun r => r.val.cell) := by decide +kernel
theorem sign371_rows : RootBands.Band371.sheet.rows = sign371.map (fun r => r.val.cell) := by decide +kernel
theorem sign372_rows : RootBands.Band372.sheet.rows = sign372.map (fun r => r.val.cell) := by decide +kernel
theorem sign373_rows : RootBands.Band373.sheet.rows = sign373.map (fun r => r.val.cell) := by decide +kernel
theorem sign374_rows : RootBands.Band374.sheet.rows = sign374.map (fun r => r.val.cell) := by decide +kernel
theorem sign375_rows : RootBands.Band375.sheet.rows = sign375.map (fun r => r.val.cell) := by decide +kernel
theorem sign376_rows : RootBands.Band376.sheet.rows = sign376.map (fun r => r.val.cell) := by decide +kernel
theorem sign377_rows : RootBands.Band377.sheet.rows = sign377.map (fun r => r.val.cell) := by decide +kernel
theorem sign378_rows : RootBands.Band378.sheet.rows = sign378.map (fun r => r.val.cell) := by decide +kernel
theorem sign379_rows : RootBands.Band379.sheet.rows = sign379.map (fun r => r.val.cell) := by decide +kernel
theorem sign380_rows : RootBands.Band380.sheet.rows = sign380.map (fun r => r.val.cell) := by decide +kernel
theorem sign381_rows : RootBands.Band381.sheet.rows = sign381.map (fun r => r.val.cell) := by decide +kernel
theorem sign382_rows : RootBands.Band382.sheet.rows = sign382.map (fun r => r.val.cell) := by decide +kernel
theorem sign383_rows : RootBands.Band383.sheet.rows = sign383.map (fun r => r.val.cell) := by decide +kernel
theorem band11_rows : RootBands.plan11.rows = band11.map (fun r => r.val.cell) := by
  change [RootBands.Band352.sheet.rows,RootBands.Band353.sheet.rows,RootBands.Band354.sheet.rows,RootBands.Band355.sheet.rows,RootBands.Band356.sheet.rows,RootBands.Band357.sheet.rows,RootBands.Band358.sheet.rows,RootBands.Band359.sheet.rows,RootBands.Band360.sheet.rows,RootBands.Band361.sheet.rows,RootBands.Band362.sheet.rows,RootBands.Band363.sheet.rows,RootBands.Band364.sheet.rows,RootBands.Band365.sheet.rows,RootBands.Band366.sheet.rows,RootBands.Band367.sheet.rows,RootBands.Band368.sheet.rows,RootBands.Band369.sheet.rows,RootBands.Band370.sheet.rows,RootBands.Band371.sheet.rows,RootBands.Band372.sheet.rows,RootBands.Band373.sheet.rows,RootBands.Band374.sheet.rows,RootBands.Band375.sheet.rows,RootBands.Band376.sheet.rows,RootBands.Band377.sheet.rows,RootBands.Band378.sheet.rows,RootBands.Band379.sheet.rows,RootBands.Band380.sheet.rows,RootBands.Band381.sheet.rows,RootBands.Band382.sheet.rows,RootBands.Band383.sheet.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign352_rows (congrArg₂ List.cons sign353_rows (congrArg₂ List.cons sign354_rows (congrArg₂ List.cons sign355_rows (congrArg₂ List.cons sign356_rows (congrArg₂ List.cons sign357_rows (congrArg₂ List.cons sign358_rows (congrArg₂ List.cons sign359_rows (congrArg₂ List.cons sign360_rows (congrArg₂ List.cons sign361_rows (congrArg₂ List.cons sign362_rows (congrArg₂ List.cons sign363_rows (congrArg₂ List.cons sign364_rows (congrArg₂ List.cons sign365_rows (congrArg₂ List.cons sign366_rows (congrArg₂ List.cons sign367_rows (congrArg₂ List.cons sign368_rows (congrArg₂ List.cons sign369_rows (congrArg₂ List.cons sign370_rows (congrArg₂ List.cons sign371_rows (congrArg₂ List.cons sign372_rows (congrArg₂ List.cons sign373_rows (congrArg₂ List.cons sign374_rows (congrArg₂ List.cons sign375_rows (congrArg₂ List.cons sign376_rows (congrArg₂ List.cons sign377_rows (congrArg₂ List.cons sign378_rows (congrArg₂ List.cons sign379_rows (congrArg₂ List.cons sign380_rows (congrArg₂ List.cons sign381_rows (congrArg₂ List.cons sign382_rows (congrArg₂ List.cons sign383_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band11,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
