module

public import UniformTail.Windows.Band00
public import UniformTail.RootBands.Plan00

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem sign000_rows : RootBands.Band000.sheet.rows = sign000.map (fun r => r.val.cell) := by decide +kernel
theorem sign001_rows : RootBands.Band001.sheet.rows = sign001.map (fun r => r.val.cell) := by decide +kernel
theorem sign002_rows : RootBands.Band002.sheet.rows = sign002.map (fun r => r.val.cell) := by decide +kernel
theorem sign003_rows : RootBands.Band003.sheet.rows = sign003.map (fun r => r.val.cell) := by decide +kernel
theorem sign004_rows : RootBands.Band004.sheet.rows = sign004.map (fun r => r.val.cell) := by decide +kernel
theorem sign005_rows : RootBands.Band005.sheet.rows = sign005.map (fun r => r.val.cell) := by decide +kernel
theorem sign006_rows : RootBands.Band006.sheet.rows = sign006.map (fun r => r.val.cell) := by decide +kernel
theorem sign007_rows : RootBands.Band007.sheet.rows = sign007.map (fun r => r.val.cell) := by decide +kernel
theorem sign008_rows : RootBands.Band008.sheet.rows = sign008.map (fun r => r.val.cell) := by decide +kernel
theorem sign009_rows : RootBands.Band009.sheet.rows = sign009.map (fun r => r.val.cell) := by decide +kernel
theorem sign010_rows : RootBands.Band010.sheet.rows = sign010.map (fun r => r.val.cell) := by decide +kernel
theorem sign011_rows : RootBands.Band011.sheet.rows = sign011.map (fun r => r.val.cell) := by decide +kernel
theorem sign012_rows : RootBands.Band012.sheet.rows = sign012.map (fun r => r.val.cell) := by decide +kernel
theorem sign013_rows : RootBands.Band013.sheet.rows = sign013.map (fun r => r.val.cell) := by decide +kernel
theorem sign014_rows : RootBands.Band014.sheet.rows = sign014.map (fun r => r.val.cell) := by decide +kernel
theorem sign015_rows : RootBands.Band015.sheet.rows = sign015.map (fun r => r.val.cell) := by decide +kernel
theorem sign016_rows : RootBands.Band016.sheet.rows = sign016.map (fun r => r.val.cell) := by decide +kernel
theorem sign017_rows : RootBands.Band017.sheet.rows = sign017.map (fun r => r.val.cell) := by decide +kernel
theorem sign018_rows : RootBands.Band018.sheet.rows = sign018.map (fun r => r.val.cell) := by decide +kernel
theorem sign019_rows : RootBands.Band019.sheet.rows = sign019.map (fun r => r.val.cell) := by decide +kernel
theorem sign020_rows : RootBands.Band020.sheet.rows = sign020.map (fun r => r.val.cell) := by decide +kernel
theorem sign021_rows : RootBands.Band021.sheet.rows = sign021.map (fun r => r.val.cell) := by decide +kernel
theorem sign022_rows : RootBands.Band022.sheet.rows = sign022.map (fun r => r.val.cell) := by decide +kernel
theorem sign023_rows : RootBands.Band023.sheet.rows = sign023.map (fun r => r.val.cell) := by decide +kernel
theorem sign024_rows : RootBands.Band024.sheet.rows = sign024.map (fun r => r.val.cell) := by decide +kernel
theorem sign025_rows : RootBands.Band025.sheet.rows = sign025.map (fun r => r.val.cell) := by decide +kernel
theorem sign026_rows : RootBands.Band026.sheet.rows = sign026.map (fun r => r.val.cell) := by decide +kernel
theorem sign027_rows : RootBands.Band027.sheet.rows = sign027.map (fun r => r.val.cell) := by decide +kernel
theorem sign028_rows : RootBands.Band028.sheet.rows = sign028.map (fun r => r.val.cell) := by decide +kernel
theorem sign029_rows : RootBands.Band029.sheet.rows = sign029.map (fun r => r.val.cell) := by decide +kernel
theorem sign030_rows : RootBands.Band030.sheet.rows = sign030.map (fun r => r.val.cell) := by decide +kernel
theorem sign031_rows : RootBands.Band031.sheet.rows = sign031.map (fun r => r.val.cell) := by decide +kernel
theorem band00_rows : RootBands.plan00.rows = band00.map (fun r => r.val.cell) := by
  change [RootBands.Band000.sheet.rows,RootBands.Band001.sheet.rows,RootBands.Band002.sheet.rows,RootBands.Band003.sheet.rows,RootBands.Band004.sheet.rows,RootBands.Band005.sheet.rows,RootBands.Band006.sheet.rows,RootBands.Band007.sheet.rows,RootBands.Band008.sheet.rows,RootBands.Band009.sheet.rows,RootBands.Band010.sheet.rows,RootBands.Band011.sheet.rows,RootBands.Band012.sheet.rows,RootBands.Band013.sheet.rows,RootBands.Band014.sheet.rows,RootBands.Band015.sheet.rows,RootBands.Band016.sheet.rows,RootBands.Band017.sheet.rows,RootBands.Band018.sheet.rows,RootBands.Band019.sheet.rows,RootBands.Band020.sheet.rows,RootBands.Band021.sheet.rows,RootBands.Band022.sheet.rows,RootBands.Band023.sheet.rows,RootBands.Band024.sheet.rows,RootBands.Band025.sheet.rows,RootBands.Band026.sheet.rows,RootBands.Band027.sheet.rows,RootBands.Band028.sheet.rows,RootBands.Band029.sheet.rows,RootBands.Band030.sheet.rows,RootBands.Band031.sheet.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign000_rows (congrArg₂ List.cons sign001_rows (congrArg₂ List.cons sign002_rows (congrArg₂ List.cons sign003_rows (congrArg₂ List.cons sign004_rows (congrArg₂ List.cons sign005_rows (congrArg₂ List.cons sign006_rows (congrArg₂ List.cons sign007_rows (congrArg₂ List.cons sign008_rows (congrArg₂ List.cons sign009_rows (congrArg₂ List.cons sign010_rows (congrArg₂ List.cons sign011_rows (congrArg₂ List.cons sign012_rows (congrArg₂ List.cons sign013_rows (congrArg₂ List.cons sign014_rows (congrArg₂ List.cons sign015_rows (congrArg₂ List.cons sign016_rows (congrArg₂ List.cons sign017_rows (congrArg₂ List.cons sign018_rows (congrArg₂ List.cons sign019_rows (congrArg₂ List.cons sign020_rows (congrArg₂ List.cons sign021_rows (congrArg₂ List.cons sign022_rows (congrArg₂ List.cons sign023_rows (congrArg₂ List.cons sign024_rows (congrArg₂ List.cons sign025_rows (congrArg₂ List.cons sign026_rows (congrArg₂ List.cons sign027_rows (congrArg₂ List.cons sign028_rows (congrArg₂ List.cons sign029_rows (congrArg₂ List.cons sign030_rows (congrArg₂ List.cons sign031_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band00,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
