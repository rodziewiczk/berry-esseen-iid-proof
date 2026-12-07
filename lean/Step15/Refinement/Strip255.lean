module
public import Step15.Windows.Catalog
public import Step15.Refinement.Strip255.Node000
public import Step15.Refinement.Strip255.Node001
public import Step15.Refinement.Strip255.Node002
public import Step15.Refinement.Strip255.Node003
public import Step15.Refinement.Strip255.Node004
public import Step15.Refinement.Strip255.Node005
public import Step15.Refinement.Strip255.Node006
public import Step15.Refinement.Strip255.Node007
public import Step15.Refinement.Strip255.Node008
public import Step15.Refinement.Strip255.Node009
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Step15.Refinement.Strip255
set_option Elab.async false
def strip : Fin 840 := ⟨255, by decide⟩
def path0 : List ClosedBranch := [⟨Node000.t, @Node000.excluded⟩, ⟨Node002.t, @Node002.excluded⟩, ⟨Node008.t, @Node008.excluded⟩]
def path1 : List ClosedBranch := [⟨Node000.t, @Node000.excluded⟩, ⟨Node002.t, @Node002.excluded⟩, ⟨Node009.t, @Node009.excluded⟩]
def path2 : List ClosedBranch := [⟨Node000.t, @Node000.excluded⟩, ⟨Node003.t, @Node003.excluded⟩, ⟨Node008.t, @Node008.excluded⟩]
def path3 : List ClosedBranch := [⟨Node000.t, @Node000.excluded⟩, ⟨Node003.t, @Node003.excluded⟩, ⟨Node009.t, @Node009.excluded⟩]
def path4 : List ClosedBranch := [⟨Node001.t, @Node001.excluded⟩, ⟨Node003.t, @Node003.excluded⟩, ⟨Node009.t, @Node009.excluded⟩]
def path5 : List ClosedBranch := [⟨Node001.t, @Node001.excluded⟩, ⟨Node004.t, @Node004.excluded⟩, ⟨Node009.t, @Node009.excluded⟩]
def path6 : List ClosedBranch := [⟨Node001.t, @Node001.excluded⟩, ⟨Node005.t, @Node005.excluded⟩, ⟨Node006.t, @Node006.excluded⟩, ⟨Node007.t, @Node007.excluded⟩, ⟨Node009.t, @Node009.excluded⟩]
def plan00 : List (List ClosedBranch) := []
theorem group00 : Covered strip Windows.band00 :=
  covered_of_routes (i:=strip) (windows:=Windows.band00) plan00 (by decide +kernel)
def plan01 : List (List ClosedBranch) := []
theorem group01 : Covered strip Windows.band01 :=
  covered_of_routes (i:=strip) (windows:=Windows.band01) plan01 (by decide +kernel)
def plan02 : List (List ClosedBranch) := []
theorem group02 : Covered strip Windows.band02 :=
  covered_of_routes (i:=strip) (windows:=Windows.band02) plan02 (by decide +kernel)
def plan03 : List (List ClosedBranch) := []
theorem group03 : Covered strip Windows.band03 :=
  covered_of_routes (i:=strip) (windows:=Windows.band03) plan03 (by decide +kernel)
def plan04 : List (List ClosedBranch) := []
theorem group04 : Covered strip Windows.band04 :=
  covered_of_routes (i:=strip) (windows:=Windows.band04) plan04 (by decide +kernel)
def plan05 : List (List ClosedBranch) := [List.replicate 11 path0].flatten
theorem group05 : Covered strip Windows.band05 :=
  covered_of_routes (i:=strip) (windows:=Windows.band05) plan05 (by decide +kernel)
def plan06 : List (List ClosedBranch) := [List.replicate 34 path0,List.replicate 1 path1,List.replicate 3 path5,List.replicate 1 path1,List.replicate 9 path5].flatten
theorem group06 : Covered strip Windows.band06 :=
  covered_of_routes (i:=strip) (windows:=Windows.band06) plan06 (by decide +kernel)
def plan07 : List (List ClosedBranch) := [List.replicate 29 path0,List.replicate 1 path1,List.replicate 6 path0,List.replicate 1 path1,List.replicate 3 path5,List.replicate 4 path0,List.replicate 1 path1,List.replicate 13 path5,List.replicate 8 path6].flatten
theorem group07 : Covered strip Windows.band07 :=
  covered_of_routes (i:=strip) (windows:=Windows.band07) plan07 (by decide +kernel)
def plan08 : List (List ClosedBranch) := [List.replicate 25 path0,List.replicate 2 path5,List.replicate 7 path0,List.replicate 1 path1,List.replicate 3 path5,List.replicate 5 path0,List.replicate 1 path1,List.replicate 6 path5,List.replicate 3 path0,List.replicate 11 path5,List.replicate 13 path6].flatten
theorem group08 : Covered strip Windows.band08 :=
  covered_of_routes (i:=strip) (windows:=Windows.band08) plan08 (by decide +kernel)
def plan09 : List (List ClosedBranch) := [List.replicate 19 path2,List.replicate 2 path5,List.replicate 7 path2,List.replicate 1 path3,List.replicate 3 path5,List.replicate 6 path2,List.replicate 1 path3,List.replicate 5 path5,List.replicate 5 path2,List.replicate 1 path3,List.replicate 8 path5,List.replicate 1 path3,List.replicate 25 path6].flatten
theorem group09 : Covered strip Windows.band09 :=
  covered_of_routes (i:=strip) (windows:=Windows.band09) plan09 (by decide +kernel)
def plan10 : List (List ClosedBranch) := [List.replicate 11 path2,List.replicate 2 path5,List.replicate 9 path2,List.replicate 3 path5,List.replicate 7 path2,List.replicate 1 path3,List.replicate 4 path5,List.replicate 6 path2,List.replicate 1 path3,List.replicate 6 path5,List.replicate 4 path2,List.replicate 1 path4,List.replicate 33 path6].flatten
theorem group10 : Covered strip Windows.band10 :=
  covered_of_routes (i:=strip) (windows:=Windows.band10) plan10 (by decide +kernel)
theorem complete : Covered strip Windows.allRows :=
  covered_groups (i:=strip) [
    ⟨Windows.band00, @group00⟩,
    ⟨Windows.band01, @group01⟩,
    ⟨Windows.band02, @group02⟩,
    ⟨Windows.band03, @group03⟩,
    ⟨Windows.band04, @group04⟩,
    ⟨Windows.band05, @group05⟩,
    ⟨Windows.band06, @group06⟩,
    ⟨Windows.band07, @group07⟩,
    ⟨Windows.band08, @group08⟩,
    ⟨Windows.band09, @group09⟩,
    ⟨Windows.band10, @group10⟩]
end Sharp.Step15.Refinement.Strip255
