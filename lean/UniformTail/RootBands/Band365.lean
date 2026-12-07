module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band365
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨132971/96000,11361/8000⟩, ⟨-14663758917/160000000000,-4887919639/80000000000⟩, (RationalRange.mk (-118307071/200000000) (2920864199/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (77/32) (56543/25000) .defect [⟨(9517174/10000000),(21063777/10000000),(24708162/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (77/32) (56543/25000) .defect [⟨(9771797/10000000),(20616655/10000000),(24982086/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (77/32) (56543/25000) .defect [⟨(10001239/10000000),(20025616/10000000),(25173402/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (77/32) (56543/25000) .defect [⟨(10170863/10000000),(19397052/10000000),(25254391/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (77/32) (56543/25000) .defect [⟨(10304904/10000000),(18757982/10000000),(25251726/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (77/32) (56543/25000) .defect [⟨(10406583/10000000),(18110652/10000000),(25180201/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (77/32) (56543/25000) .defect [⟨(10474978/10000000),(17456887/10000000),(25043713/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (77/32) (56543/25000) .defect [⟨(10482580/10000000),(16773835/10000000),(24825461/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (77/32) (56543/25000) .defect [⟨(10456685/10000000),(16101371/10000000),(24550245/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (77/32) (56543/25000) .defect [⟨(10404534/10000000),(15452181/10000000),(24227359/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (77/32) (56543/25000) .defect [⟨(10441938/10000000),(14992611/10000000),(24189348/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (77/32) (56543/25000) .defect [⟨(10476792/10000000),(14584074/10000000),(24256244/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (77/32) (56543/25000) .defect [⟨(10456073/10000000),(14132305/10000000),(24243446/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (77/32) (56543/25000) .defect [⟨(10228019/10000000),(13658773/10000000),(23822780/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[13]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[13]'(by decide)).beta (Fifteen.Seed.band11.val.signs[13]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band11.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band365
