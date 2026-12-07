module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band232
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨119527/96000,15361/12000⟩, ⟨-4096024031/20000000000,-28672168217/160000000000⟩, (RationalRange.mk (-19021457611/30000000000) (-3999334397/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (7369/3125) (4209/2500) .defect [⟨(9781337/10000000),(18775644/10000000),(27863719/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (7369/3125) (4209/2500) .defect [⟨(9797571/10000000),(18337401/10000000),(27700908/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (7369/3125) (4209/2500) .defect [⟨(9800812/10000000),(17876410/10000000),(27508293/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (7369/3125) (4209/2500) .defect [⟨(9812169/10000000),(17438748/10000000),(27306355/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (7369/3125) (4209/2500) .defect [⟨(9787275/10000000),(16976436/10000000),(27056031/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (7369/3125) (4209/2500) .defect [⟨(9747696/10000000),(16513343/10000000),(26778175/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (7369/3125) (4209/2500) .defect [⟨(9695500/10000000),(16051947/10000000),(26475677/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (7369/3125) (4209/2500) .defect [⟨(9629260/10000000),(15595966/10000000),(26148205/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (7369/3125) (4209/2500) .defect [⟨(9529716/10000000),(15131974/10000000),(25779619/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (7369/3125) (4209/2500) .defect [⟨(9438437/10000000),(14691080/10000000),(25407393/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (7369/3125) (4209/2500) .defect [⟨(9335924/10000000),(14252983/10000000),(25014932/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (7369/3125) (4209/2500) .defect [⟨(9200756/10000000),(13795466/10000000),(24584021/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (7369/3125) (4209/2500) .defect [⟨(9047746/10000000),(13333780/10000000),(24128172/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (7369/3125) (4209/2500) .defect [⟨(8710465/10000000),(12906814/10000000),(23174458/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[8]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[8]'(by decide)).beta (Fifteen.Seed.band07.val.signs[8]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band07.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band232
