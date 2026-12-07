module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band394
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨11361/8000,139693/96000⟩, ⟨-15164988753/80000000000,-5054996251/32000000000⟩, (RationalRange.mk (-11792962843/15000000000) (1457908891/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (32487/12500) (216537/100000) .defect [⟨(13886341/10000000),(22499402/10000000),(32007976/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (32487/12500) (216537/100000) .defect [⟨(14045847/10000000),(21825268/10000000),(31894564/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (32487/12500) (216537/100000) .defect [⟨(14194968/10000000),(21165377/10000000),(31730667/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (32487/12500) (216537/100000) .defect [⟨(14303771/10000000),(20496366/10000000),(31499617/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (32487/12500) (216537/100000) .defect [⟨(14343035/10000000),(19795759/10000000),(31186101/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (32487/12500) (216537/100000) .defect [⟨(14337648/10000000),(19086618/10000000),(30812028/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (32487/12500) (216537/100000) .defect [⟨(14264695/10000000),(18351129/10000000),(30365621/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (32487/12500) (216537/100000) .defect [⟨(14185513/10000000),(17644962/10000000),(29891411/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (32487/12500) (216537/100000) .defect [⟨(14037489/10000000),(16933371/10000000),(29349964/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (32487/12500) (216537/100000) .defect [⟨(13854426/10000000),(16223935/10000000),(28766193/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (32487/12500) (216537/100000) .defect [⟨(13640997/10000000),(15520725/10000000),(28145008/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (32487/12500) (216537/100000) .defect [⟨(13393003/10000000),(14820499/10000000),(27485169/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (32487/12500) (216537/100000) .defect [⟨(13093421/10000000),(14116338/10000000),(26777200/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (32487/12500) (216537/100000) .defect [⟨(12555451/10000000),(13564179/10000000),(25739611/10000000)⟩] .empty)
  | ⟨k+14, h⟩ => by omega

private theorem checked0 : (witness 0).check (cell 0) ceiling := by decide +kernel
private theorem checked1 : (witness 1).check (cell 1) ceiling := by decide +kernel
private theorem checked2 : (witness 2).check (cell 2) ceiling := by decide +kernel
private theorem checked3 : (witness 3).check (cell 3) ceiling := by decide +kernel
private theorem checked4 : (witness 4).check (cell 4) ceiling := by decide +kernel
private theorem checked5 : (witness 5).check (cell 5) ceiling := by decide +kernel
private theorem checked6 : (witness 6).check (cell 6) ceiling := by decide +kernel
private theorem checked7 : (witness 7).check (cell 7) ceiling := by decide +kernel
private theorem checked8 : (witness 8).check (cell 8) ceiling := by decide +kernel
private theorem checked9 : (witness 9).check (cell 9) ceiling := by decide +kernel
private theorem checked10 : (witness 10).check (cell 10) ceiling := by decide +kernel
private theorem checked11 : (witness 11).check (cell 11) ceiling := by decide +kernel
private theorem checked12 : (witness 12).check (cell 12) ceiling := by decide +kernel
private theorem checked13 : (witness 13).check (cell 13) ceiling := by decide +kernel

theorem checked (i : Fin 14) : (witness i).check (cell i) ceiling := match i with
  | ⟨0, _⟩ => checked0
  | ⟨1, _⟩ => checked1
  | ⟨2, _⟩ => checked2
  | ⟨3, _⟩ => checked3
  | ⟨4, _⟩ => checked4
  | ⟨5, _⟩ => checked5
  | ⟨6, _⟩ => checked6
  | ⟨7, _⟩ => checked7
  | ⟨8, _⟩ => checked8
  | ⟨9, _⟩ => checked9
  | ⟨10, _⟩ => checked10
  | ⟨11, _⟩ => checked11
  | ⟨12, _⟩ => checked12
  | ⟨13, _⟩ => checked13
  | ⟨k+14, h⟩ => by omega

noncomputable def sheet : RootSheet Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[10]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[10]'(by decide)).beta (Fifteen.Seed.band12.val.signs[10]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band12.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band394
