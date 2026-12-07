module
public import Seventeen.Windows.Band05
public import Seventeen.Projection.Band05
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Seventeen.Windows
open Projection
theorem sign160_rows : signed160.rows =
    sign160.map (fun w => w.val.cell) := by decide +kernel
theorem sign161_rows : signed161.rows =
    sign161.map (fun w => w.val.cell) := by decide +kernel
theorem sign162_rows : signed162.rows =
    sign162.map (fun w => w.val.cell) := by decide +kernel
theorem sign163_rows : signed163.rows =
    sign163.map (fun w => w.val.cell) := by decide +kernel
theorem sign164_rows : signed164.rows =
    sign164.map (fun w => w.val.cell) := by decide +kernel
theorem sign165_rows : signed165.rows =
    sign165.map (fun w => w.val.cell) := by decide +kernel
theorem sign166_rows : signed166.rows =
    sign166.map (fun w => w.val.cell) := by decide +kernel
theorem sign167_rows : signed167.rows =
    sign167.map (fun w => w.val.cell) := by decide +kernel
theorem sign168_rows : signed168.rows =
    sign168.map (fun w => w.val.cell) := by decide +kernel
theorem sign169_rows : signed169.rows =
    sign169.map (fun w => w.val.cell) := by decide +kernel
theorem sign170_rows : signed170.rows =
    sign170.map (fun w => w.val.cell) := by decide +kernel
theorem sign171_rows : signed171.rows =
    sign171.map (fun w => w.val.cell) := by decide +kernel
theorem sign172_rows : signed172.rows =
    sign172.map (fun w => w.val.cell) := by decide +kernel
theorem sign173_rows : signed173.rows =
    sign173.map (fun w => w.val.cell) := by decide +kernel
theorem sign174_rows : signed174.rows =
    sign174.map (fun w => w.val.cell) := by decide +kernel
theorem sign175_rows : signed175.rows =
    sign175.map (fun w => w.val.cell) := by decide +kernel
theorem sign176_rows : signed176.rows =
    sign176.map (fun w => w.val.cell) := by decide +kernel
theorem sign177_rows : signed177.rows =
    sign177.map (fun w => w.val.cell) := by decide +kernel
theorem sign178_rows : signed178.rows =
    sign178.map (fun w => w.val.cell) := by decide +kernel
theorem sign179_rows : signed179.rows =
    sign179.map (fun w => w.val.cell) := by decide +kernel
theorem sign180_rows : signed180.rows =
    sign180.map (fun w => w.val.cell) := by decide +kernel
theorem sign181_rows : signed181.rows =
    sign181.map (fun w => w.val.cell) := by decide +kernel
theorem sign182_rows : signed182.rows =
    sign182.map (fun w => w.val.cell) := by decide +kernel
theorem sign183_rows : signed183.rows =
    sign183.map (fun w => w.val.cell) := by decide +kernel
theorem sign184_rows : signed184.rows =
    sign184.map (fun w => w.val.cell) := by decide +kernel
theorem sign185_rows : signed185.rows =
    sign185.map (fun w => w.val.cell) := by decide +kernel
theorem sign186_rows : signed186.rows =
    sign186.map (fun w => w.val.cell) := by decide +kernel
theorem sign187_rows : signed187.rows =
    sign187.map (fun w => w.val.cell) := by decide +kernel
theorem sign188_rows : signed188.rows =
    sign188.map (fun w => w.val.cell) := by decide +kernel
theorem sign189_rows : signed189.rows =
    sign189.map (fun w => w.val.cell) := by decide +kernel
theorem sign190_rows : signed190.rows =
    sign190.map (fun w => w.val.cell) := by decide +kernel
theorem sign191_rows : signed191.rows =
    sign191.map (fun w => w.val.cell) := by decide +kernel
theorem band05_rows : (Jump.BandPlan.replay certifiedBand05).rows = band05.map (fun r => r.val.cell) := by
  change [signed160.rows,signed161.rows,signed162.rows,signed163.rows,signed164.rows,signed165.rows,signed166.rows,signed167.rows,signed168.rows,signed169.rows,signed170.rows,signed171.rows,signed172.rows,signed173.rows,signed174.rows,signed175.rows,signed176.rows,signed177.rows,signed178.rows,signed179.rows,signed180.rows,signed181.rows,signed182.rows,signed183.rows,signed184.rows,signed185.rows,signed186.rows,signed187.rows,signed188.rows,signed189.rows,signed190.rows,signed191.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign160_rows (congrArg₂ List.cons sign161_rows (congrArg₂ List.cons sign162_rows (congrArg₂ List.cons sign163_rows (congrArg₂ List.cons sign164_rows (congrArg₂ List.cons sign165_rows (congrArg₂ List.cons sign166_rows (congrArg₂ List.cons sign167_rows (congrArg₂ List.cons sign168_rows (congrArg₂ List.cons sign169_rows (congrArg₂ List.cons sign170_rows (congrArg₂ List.cons sign171_rows (congrArg₂ List.cons sign172_rows (congrArg₂ List.cons sign173_rows (congrArg₂ List.cons sign174_rows (congrArg₂ List.cons sign175_rows (congrArg₂ List.cons sign176_rows (congrArg₂ List.cons sign177_rows (congrArg₂ List.cons sign178_rows (congrArg₂ List.cons sign179_rows (congrArg₂ List.cons sign180_rows (congrArg₂ List.cons sign181_rows (congrArg₂ List.cons sign182_rows (congrArg₂ List.cons sign183_rows (congrArg₂ List.cons sign184_rows (congrArg₂ List.cons sign185_rows (congrArg₂ List.cons sign186_rows (congrArg₂ List.cons sign187_rows (congrArg₂ List.cons sign188_rows (congrArg₂ List.cons sign189_rows (congrArg₂ List.cons sign190_rows (congrArg₂ List.cons sign191_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band05,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]
end Sharp.Seventeen.Windows
