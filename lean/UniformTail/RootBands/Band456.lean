module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band456
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨-268065747/1000000000,-1876460229/8000000000⟩, (RationalRange.mk (-2422690797/2500000000) (-427161693/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (56797/20000) (216537/100000) .defect [⟨(19467786/10000000),(24127220/10000000),(39373978/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (56797/20000) (216537/100000) .defect [⟨(19564328/10000000),(23393143/10000000),(38924877/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (56797/20000) (216537/100000) .defect [⟨(19600873/10000000),(22643378/10000000),(38411749/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (56797/20000) (216537/100000) .defect [⟨(19594548/10000000),(21892740/10000000),(37849335/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (56797/20000) (216537/100000) .defect [⟨(19499596/10000000),(21107662/10000000),(37213973/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (56797/20000) (216537/100000) .defect [⟨(19357491/10000000),(20320838/10000000),(36533793/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (56797/20000) (216537/100000) .defect [⟨(19176258/10000000),(19538863/10000000),(35815974/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (56797/20000) (216537/100000) .defect [⟨(18944708/10000000),(18766650/10000000),(35056067/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (56797/20000) (216537/100000) .defect [⟨(18642032/10000000),(17987176/10000000),(34243889/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (56797/20000) (216537/100000) .defect [⟨(18296947/10000000),(17209577/10000000),(33397512/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (56797/20000) (216537/100000) .defect [⟨(17922318/10000000),(16442967/10000000),(32525398/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (56797/20000) (216537/100000) .defect [⟨(17515686/10000000),(15685335/10000000),(31626952/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (56797/20000) (216537/100000) .defect [⟨(17048631/10000000),(14916899/10000000),(30685529/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (56797/20000) (216537/100000) .defect [⟨(15964276/10000000),(14164766/10000000),(28785439/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[8]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[8]'(by decide)).beta (Fifteen.Seed.band14.val.signs[8]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band456
