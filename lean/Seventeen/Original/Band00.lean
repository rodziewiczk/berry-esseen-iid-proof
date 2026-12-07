module
public import Seventeen.Windows.Band00
public import Seventeen.Projection.Band00
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Seventeen.Windows
open Projection
theorem sign000_rows : signed000.rows =
    sign000.map (fun w => w.val.cell) := by decide +kernel
theorem sign001_rows : signed001.rows =
    sign001.map (fun w => w.val.cell) := by decide +kernel
theorem sign002_rows : signed002.rows =
    sign002.map (fun w => w.val.cell) := by decide +kernel
theorem sign003_rows : signed003.rows =
    sign003.map (fun w => w.val.cell) := by decide +kernel
theorem sign004_rows : signed004.rows =
    sign004.map (fun w => w.val.cell) := by decide +kernel
theorem sign005_rows : signed005.rows =
    sign005.map (fun w => w.val.cell) := by decide +kernel
theorem sign006_rows : signed006.rows =
    sign006.map (fun w => w.val.cell) := by decide +kernel
theorem sign007_rows : signed007.rows =
    sign007.map (fun w => w.val.cell) := by decide +kernel
theorem sign008_rows : signed008.rows =
    sign008.map (fun w => w.val.cell) := by decide +kernel
theorem sign009_rows : signed009.rows =
    sign009.map (fun w => w.val.cell) := by decide +kernel
theorem sign010_rows : signed010.rows =
    sign010.map (fun w => w.val.cell) := by decide +kernel
theorem sign011_rows : signed011.rows =
    sign011.map (fun w => w.val.cell) := by decide +kernel
theorem sign012_rows : signed012.rows =
    sign012.map (fun w => w.val.cell) := by decide +kernel
theorem sign013_rows : signed013.rows =
    sign013.map (fun w => w.val.cell) := by decide +kernel
theorem sign014_rows : signed014.rows =
    sign014.map (fun w => w.val.cell) := by decide +kernel
theorem sign015_rows : signed015.rows =
    sign015.map (fun w => w.val.cell) := by decide +kernel
theorem sign016_rows : signed016.rows =
    sign016.map (fun w => w.val.cell) := by decide +kernel
theorem sign017_rows : signed017.rows =
    sign017.map (fun w => w.val.cell) := by decide +kernel
theorem sign018_rows : signed018.rows =
    sign018.map (fun w => w.val.cell) := by decide +kernel
theorem sign019_rows : signed019.rows =
    sign019.map (fun w => w.val.cell) := by decide +kernel
theorem sign020_rows : signed020.rows =
    sign020.map (fun w => w.val.cell) := by decide +kernel
theorem sign021_rows : signed021.rows =
    sign021.map (fun w => w.val.cell) := by decide +kernel
theorem sign022_rows : signed022.rows =
    sign022.map (fun w => w.val.cell) := by decide +kernel
theorem sign023_rows : signed023.rows =
    sign023.map (fun w => w.val.cell) := by decide +kernel
theorem sign024_rows : signed024.rows =
    sign024.map (fun w => w.val.cell) := by decide +kernel
theorem sign025_rows : signed025.rows =
    sign025.map (fun w => w.val.cell) := by decide +kernel
theorem sign026_rows : signed026.rows =
    sign026.map (fun w => w.val.cell) := by decide +kernel
theorem sign027_rows : signed027.rows =
    sign027.map (fun w => w.val.cell) := by decide +kernel
theorem sign028_rows : signed028.rows =
    sign028.map (fun w => w.val.cell) := by decide +kernel
theorem sign029_rows : signed029.rows =
    sign029.map (fun w => w.val.cell) := by decide +kernel
theorem sign030_rows : signed030.rows =
    sign030.map (fun w => w.val.cell) := by decide +kernel
theorem sign031_rows : signed031.rows =
    sign031.map (fun w => w.val.cell) := by decide +kernel
theorem band00_rows : (Jump.BandPlan.replay certifiedBand00).rows = band00.map (fun r => r.val.cell) := by
  change [signed000.rows,signed001.rows,signed002.rows,signed003.rows,signed004.rows,signed005.rows,signed006.rows,signed007.rows,signed008.rows,signed009.rows,signed010.rows,signed011.rows,signed012.rows,signed013.rows,signed014.rows,signed015.rows,signed016.rows,signed017.rows,signed018.rows,signed019.rows,signed020.rows,signed021.rows,signed022.rows,signed023.rows,signed024.rows,signed025.rows,signed026.rows,signed027.rows,signed028.rows,signed029.rows,signed030.rows,signed031.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons sign000_rows (congrArg₂ List.cons sign001_rows (congrArg₂ List.cons sign002_rows (congrArg₂ List.cons sign003_rows (congrArg₂ List.cons sign004_rows (congrArg₂ List.cons sign005_rows (congrArg₂ List.cons sign006_rows (congrArg₂ List.cons sign007_rows (congrArg₂ List.cons sign008_rows (congrArg₂ List.cons sign009_rows (congrArg₂ List.cons sign010_rows (congrArg₂ List.cons sign011_rows (congrArg₂ List.cons sign012_rows (congrArg₂ List.cons sign013_rows (congrArg₂ List.cons sign014_rows (congrArg₂ List.cons sign015_rows (congrArg₂ List.cons sign016_rows (congrArg₂ List.cons sign017_rows (congrArg₂ List.cons sign018_rows (congrArg₂ List.cons sign019_rows (congrArg₂ List.cons sign020_rows (congrArg₂ List.cons sign021_rows (congrArg₂ List.cons sign022_rows (congrArg₂ List.cons sign023_rows (congrArg₂ List.cons sign024_rows (congrArg₂ List.cons sign025_rows (congrArg₂ List.cons sign026_rows (congrArg₂ List.cons sign027_rows (congrArg₂ List.cons sign028_rows (congrArg₂ List.cons sign029_rows (congrArg₂ List.cons sign030_rows (congrArg₂ List.cons sign031_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))))))))))).trans ?_
  simp only [band00,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]
end Sharp.Seventeen.Windows
