module
public import Seventeen.Windows.Catalog
public import Seventeen.Projection.Complete
public import Seventeen.Original.Band00
public import Seventeen.Original.Band01
public import Seventeen.Original.Band02
public import Seventeen.Original.Band03
public import Seventeen.Original.Band04
public import Seventeen.Original.Band05
public import Seventeen.Original.Band06
public import Seventeen.Original.Band07
public import Seventeen.Original.Band08
public import Seventeen.Original.Band09
public import Seventeen.Original.Band10
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Seventeen.Windows
open Projection
theorem original_rows : Projection.table.rows = allRows.map (fun r => r.val.cell) := by
  change [(Jump.BandPlan.replay certifiedBand00).rows,(Jump.BandPlan.replay certifiedBand01).rows,(Jump.BandPlan.replay certifiedBand02).rows,(Jump.BandPlan.replay certifiedBand03).rows,(Jump.BandPlan.replay certifiedBand04).rows,(Jump.BandPlan.replay certifiedBand05).rows,(Jump.BandPlan.replay certifiedBand06).rows,(Jump.BandPlan.replay certifiedBand07).rows,(Jump.BandPlan.replay certifiedBand08).rows,(Jump.BandPlan.replay certifiedBand09).rows,(Jump.BandPlan.replay certifiedBand10).rows,([] : List ProjectedCell),([] : List ProjectedCell),([] : List ProjectedCell),([] : List ProjectedCell),([] : List ProjectedCell),([] : List ProjectedCell),([] : List ProjectedCell),([] : List ProjectedCell),([] : List ProjectedCell),([] : List ProjectedCell),([] : List ProjectedCell),([] : List ProjectedCell),([] : List ProjectedCell)].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons band00_rows (congrArg₂ List.cons band01_rows (congrArg₂ List.cons band02_rows (congrArg₂ List.cons band03_rows (congrArg₂ List.cons band04_rows (congrArg₂ List.cons band05_rows (congrArg₂ List.cons band06_rows (congrArg₂ List.cons band07_rows (congrArg₂ List.cons band08_rows (congrArg₂ List.cons band09_rows (congrArg₂ List.cons band10_rows (congrArg₂ List.cons (rfl : ([] : List ProjectedCell) = []) (congrArg₂ List.cons (rfl : ([] : List ProjectedCell) = []) (congrArg₂ List.cons (rfl : ([] : List ProjectedCell) = []) (congrArg₂ List.cons (rfl : ([] : List ProjectedCell) = []) (congrArg₂ List.cons (rfl : ([] : List ProjectedCell) = []) (congrArg₂ List.cons (rfl : ([] : List ProjectedCell) = []) (congrArg₂ List.cons (rfl : ([] : List ProjectedCell) = []) (congrArg₂ List.cons (rfl : ([] : List ProjectedCell) = []) (congrArg₂ List.cons (rfl : ([] : List ProjectedCell) = []) (congrArg₂ List.cons (rfl : ([] : List ProjectedCell) = []) (congrArg₂ List.cons (rfl : ([] : List ProjectedCell) = []) (congrArg₂ List.cons (rfl : ([] : List ProjectedCell) = []) (congrArg₂ List.cons (rfl : ([] : List ProjectedCell) = []) ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))).trans ?_
  simp only [allRows,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil,List.nil_append]
end Sharp.Seventeen.Windows
