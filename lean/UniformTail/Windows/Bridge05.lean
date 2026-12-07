module

public import UniformTail.Windows.Band05
public import UniformTail.RootBands.Plan05

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sign160_rows : RootBands.Band160.sheet.rows = sign160.map (fun r => r.val.cell) := by decide +kernel
theorem sign161_rows : RootBands.Band161.sheet.rows = sign161.map (fun r => r.val.cell) := by decide +kernel
theorem sign162_rows : RootBands.Band162.sheet.rows = sign162.map (fun r => r.val.cell) := by decide +kernel
theorem sign163_rows : RootBands.Band163.sheet.rows = sign163.map (fun r => r.val.cell) := by decide +kernel
theorem sign164_rows : RootBands.Band164.sheet.rows = sign164.map (fun r => r.val.cell) := by decide +kernel
theorem sign165_rows : RootBands.Band165.sheet.rows = sign165.map (fun r => r.val.cell) := by decide +kernel
theorem sign166_rows : RootBands.Band166.sheet.rows = sign166.map (fun r => r.val.cell) := by decide +kernel
theorem sign167_rows : RootBands.Band167.sheet.rows = sign167.map (fun r => r.val.cell) := by decide +kernel
theorem sign168_rows : RootBands.Band168.sheet.rows = sign168.map (fun r => r.val.cell) := by decide +kernel
theorem sign169_rows : RootBands.Band169.sheet.rows = sign169.map (fun r => r.val.cell) := by decide +kernel
theorem sign170_rows : RootBands.Band170.sheet.rows = sign170.map (fun r => r.val.cell) := by decide +kernel
theorem sign171_rows : RootBands.Band171.sheet.rows = sign171.map (fun r => r.val.cell) := by decide +kernel
theorem sign172_rows : RootBands.Band172.sheet.rows = sign172.map (fun r => r.val.cell) := by decide +kernel
theorem sign173_rows : RootBands.Band173.sheet.rows = sign173.map (fun r => r.val.cell) := by decide +kernel
theorem sign174_rows : RootBands.Band174.sheet.rows = sign174.map (fun r => r.val.cell) := by decide +kernel
theorem sign175_rows : RootBands.Band175.sheet.rows = sign175.map (fun r => r.val.cell) := by decide +kernel
theorem sign176_rows : RootBands.Band176.sheet.rows = sign176.map (fun r => r.val.cell) := by decide +kernel
theorem sign177_rows : RootBands.Band177.sheet.rows = sign177.map (fun r => r.val.cell) := by decide +kernel
theorem sign178_rows : RootBands.Band178.sheet.rows = sign178.map (fun r => r.val.cell) := by decide +kernel
theorem sign179_rows : RootBands.Band179.sheet.rows = sign179.map (fun r => r.val.cell) := by decide +kernel
theorem sign180_rows : RootBands.Band180.sheet.rows = sign180.map (fun r => r.val.cell) := by decide +kernel
theorem sign181_rows : RootBands.Band181.sheet.rows = sign181.map (fun r => r.val.cell) := by decide +kernel
theorem sign182_rows : RootBands.Band182.sheet.rows = sign182.map (fun r => r.val.cell) := by decide +kernel
theorem sign183_rows : RootBands.Band183.sheet.rows = sign183.map (fun r => r.val.cell) := by decide +kernel
theorem sign184_rows : RootBands.Band184.sheet.rows = sign184.map (fun r => r.val.cell) := by decide +kernel
theorem sign185_rows : RootBands.Band185.sheet.rows = sign185.map (fun r => r.val.cell) := by decide +kernel
theorem sign186_rows : RootBands.Band186.sheet.rows = sign186.map (fun r => r.val.cell) := by decide +kernel
theorem sign187_rows : RootBands.Band187.sheet.rows = sign187.map (fun r => r.val.cell) := by decide +kernel
theorem sign188_rows : RootBands.Band188.sheet.rows = sign188.map (fun r => r.val.cell) := by decide +kernel
theorem sign189_rows : RootBands.Band189.sheet.rows = sign189.map (fun r => r.val.cell) := by decide +kernel
theorem sign190_rows : RootBands.Band190.sheet.rows = sign190.map (fun r => r.val.cell) := by decide +kernel
theorem sign191_rows : RootBands.Band191.sheet.rows = sign191.map (fun r => r.val.cell) := by decide +kernel
theorem band05_rows : RootBands.plan05.rows = band05.map (fun r => r.val.cell) := by
  change [RootBands.Band160.sheet.rows,RootBands.Band161.sheet.rows,RootBands.Band162.sheet.rows,RootBands.Band163.sheet.rows,RootBands.Band164.sheet.rows,RootBands.Band165.sheet.rows,RootBands.Band166.sheet.rows,RootBands.Band167.sheet.rows,RootBands.Band168.sheet.rows,RootBands.Band169.sheet.rows,RootBands.Band170.sheet.rows,RootBands.Band171.sheet.rows,RootBands.Band172.sheet.rows,RootBands.Band173.sheet.rows,RootBands.Band174.sheet.rows,RootBands.Band175.sheet.rows,RootBands.Band176.sheet.rows,RootBands.Band177.sheet.rows,RootBands.Band178.sheet.rows,RootBands.Band179.sheet.rows,RootBands.Band180.sheet.rows,RootBands.Band181.sheet.rows,RootBands.Band182.sheet.rows,RootBands.Band183.sheet.rows,RootBands.Band184.sheet.rows,RootBands.Band185.sheet.rows,RootBands.Band186.sheet.rows,RootBands.Band187.sheet.rows,RootBands.Band188.sheet.rows,RootBands.Band189.sheet.rows,RootBands.Band190.sheet.rows,RootBands.Band191.sheet.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign160_rows (congrArg₂ List.cons sign161_rows (congrArg₂ List.cons sign162_rows (congrArg₂ List.cons sign163_rows (congrArg₂ List.cons sign164_rows (congrArg₂ List.cons sign165_rows (congrArg₂ List.cons sign166_rows (congrArg₂ List.cons sign167_rows (congrArg₂ List.cons sign168_rows (congrArg₂ List.cons sign169_rows (congrArg₂ List.cons sign170_rows (congrArg₂ List.cons sign171_rows (congrArg₂ List.cons sign172_rows (congrArg₂ List.cons sign173_rows (congrArg₂ List.cons sign174_rows (congrArg₂ List.cons sign175_rows (congrArg₂ List.cons sign176_rows (congrArg₂ List.cons sign177_rows (congrArg₂ List.cons sign178_rows (congrArg₂ List.cons sign179_rows (congrArg₂ List.cons sign180_rows (congrArg₂ List.cons sign181_rows (congrArg₂ List.cons sign182_rows (congrArg₂ List.cons sign183_rows (congrArg₂ List.cons sign184_rows (congrArg₂ List.cons sign185_rows (congrArg₂ List.cons sign186_rows (congrArg₂ List.cons sign187_rows (congrArg₂ List.cons sign188_rows (congrArg₂ List.cons sign189_rows (congrArg₂ List.cons sign190_rows (congrArg₂ List.cons sign191_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band05,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
