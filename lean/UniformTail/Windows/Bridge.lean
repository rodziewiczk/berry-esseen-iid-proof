module

public import UniformTail.RootBands.Catalog
public import UniformTail.Windows.Catalog
public import UniformTail.Windows.Bridge00
public import UniformTail.Windows.Bridge01
public import UniformTail.Windows.Bridge02
public import UniformTail.Windows.Bridge03
public import UniformTail.Windows.Bridge04
public import UniformTail.Windows.Bridge05
public import UniformTail.Windows.Bridge06
public import UniformTail.Windows.Bridge07
public import UniformTail.Windows.Bridge08
public import UniformTail.Windows.Bridge09
public import UniformTail.Windows.Bridge10
public import UniformTail.Windows.Bridge11
public import UniformTail.Windows.Bridge12
public import UniformTail.Windows.Bridge13
public import UniformTail.Windows.Bridge14
public import UniformTail.Windows.Bridge15
public import UniformTail.Windows.Bridge16
public import UniformTail.Windows.Bridge17
public import UniformTail.Windows.Bridge18
public import UniformTail.Windows.Bridge19
public import UniformTail.Windows.Bridge20
public import UniformTail.Windows.Bridge21
public import UniformTail.Windows.Bridge22
public import UniformTail.Windows.Bridge23

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem catalog_rows : RootBands.catalog.rows = allWindows.map (fun r => r.val.cell) := by
  change [RootBands.plan00.rows,RootBands.plan01.rows,RootBands.plan02.rows,RootBands.plan03.rows,RootBands.plan04.rows,RootBands.plan05.rows,RootBands.plan06.rows,RootBands.plan07.rows,RootBands.plan08.rows,RootBands.plan09.rows,RootBands.plan10.rows,RootBands.plan11.rows,RootBands.plan12.rows,RootBands.plan13.rows,RootBands.plan14.rows,RootBands.plan15.rows,RootBands.plan16.rows,RootBands.plan17.rows,RootBands.plan18.rows,RootBands.plan19.rows,RootBands.plan20.rows,RootBands.plan21.rows,RootBands.plan22.rows,RootBands.plan23.rows].flatten = _
  refine (congrArg List.flatten (congrArg₂ List.cons band00_rows (congrArg₂ List.cons band01_rows (congrArg₂ List.cons band02_rows (congrArg₂ List.cons band03_rows (congrArg₂ List.cons band04_rows (congrArg₂ List.cons band05_rows (congrArg₂ List.cons band06_rows (congrArg₂ List.cons band07_rows (congrArg₂ List.cons band08_rows (congrArg₂ List.cons band09_rows (congrArg₂ List.cons band10_rows (congrArg₂ List.cons band11_rows (congrArg₂ List.cons band12_rows (congrArg₂ List.cons band13_rows (congrArg₂ List.cons band14_rows (congrArg₂ List.cons band15_rows (congrArg₂ List.cons band16_rows (congrArg₂ List.cons band17_rows (congrArg₂ List.cons band18_rows (congrArg₂ List.cons band19_rows (congrArg₂ List.cons band20_rows (congrArg₂ List.cons band21_rows (congrArg₂ List.cons band22_rows (congrArg₂ List.cons band23_rows ((rfl : ([] : List (List ProjectedCell)) = []))))))))))))))))))))))))))).trans ?_
  simp only [allWindows,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil]

end Sharp.UniformTail.Windows
