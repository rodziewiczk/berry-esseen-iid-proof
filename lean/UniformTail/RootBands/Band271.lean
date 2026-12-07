module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band271
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨15361/12000,42083/32000⟩, ⟨-4316144809/160000000000,0⟩, (RationalRange.mk (-919932971/2500000000) (10083/32000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (216537/100000) (216537/100000) .defect [⟨(5608355/10000000),(18044755/10000000),(17944140/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (216537/100000) (216537/100000) .defect [⟨(5691748/10000000),(18122397/10000000),(18262662/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (216537/100000) (216537/100000) .defect [⟨(5804108/10000000),(17618138/10000000),(18501124/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (216537/100000) (216537/100000) .defect [⟨(5928508/10000000),(17131243/10000000),(18712015/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (216537/100000) (216537/100000) .defect [⟨(6017898/10000000),(16611805/10000000),(18847463/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (216537/100000) (216537/100000) .defect [⟨(6117589/10000000),(16113339/10000000),(18958778/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (216537/100000) (216537/100000) .defect [⟨(6178450/10000000),(15582913/10000000),(18997398/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (216537/100000) (216537/100000) .defect [⟨(6223803/10000000),(15055273/10000000),(18990678/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (216537/100000) (216537/100000) .defect [⟨(6329631/10000000),(14685334/10000000),(19135963/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (216537/100000) (216537/100000) .defect [⟨(6420576/10000000),(14381334/10000000),(19376557/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (216537/100000) (216537/100000) .defect [⟨(6520157/10000000),(14090428/10000000),(19597212/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (216537/100000) (216537/100000) .defect [⟨(6580908/10000000),(13756206/10000000),(19751598/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (216537/100000) (216537/100000) .defect [⟨(6624069/10000000),(13403857/10000000),(19860928/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (216537/100000) (216537/100000) .defect [⟨(6445179/10000000),(13037095/10000000),(19380601/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[15]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[15]'(by decide)).beta (Fifteen.Seed.band08.val.signs[15]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band08.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band271
