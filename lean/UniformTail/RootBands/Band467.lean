module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band467
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨804197241/8000000000,268065747/2000000000⟩, (RationalRange.mk (-1539177387/5000000000) (7684291511/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (23099/10000) (56797/20000) .defect [⟨(11255371/10000000),(23001923/10000000),(19314445/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (23099/10000) (56797/20000) .defect [⟨(11484839/10000000),(23023125/10000000),(20091176/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (23099/10000) (56797/20000) .defect [⟨(11455055/10000000),(22519771/10000000),(20754434/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (23099/10000) (56797/20000) .defect [⟨(11409727/10000000),(21996272/10000000),(21328498/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (23099/10000) (56797/20000) .defect [⟨(11454139/10000000),(21506367/10000000),(21845820/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (23099/10000) (56797/20000) .defect [⟨(11932544/10000000),(21382310/10000000),(22714006/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (23099/10000) (56797/20000) .defect [⟨(12398117/10000000),(21213782/10000000),(23517418/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (23099/10000) (56797/20000) .defect [⟨(12843614/10000000),(21000302/10000000),(24250672/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (23099/10000) (56797/20000) .defect [⟨(13254752/10000000),(20737688/10000000),(24905754/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (23099/10000) (56797/20000) .defect [⟨(13608766/10000000),(20415498/10000000),(25469743/10000000)⟩,⟨(8967065/10000000),(11653238/10000000),(16061621/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (23099/10000) (56797/20000) .defect [⟨(13917039/10000000),(20046515/10000000),(25951339/10000000)⟩,⟨(9003941/10000000),(11323538/10000000),(15987933/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (23099/10000) (56797/20000) .defect [⟨(14150670/10000000),(19615147/10000000),(26333914/10000000)⟩,⟨(8974006/10000000),(10973113/10000000),(15777160/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (23099/10000) (56797/20000) .defect [⟨(14339468/10000000),(19146442/10000000),(26636908/10000000)⟩,⟨(8905753/10000000),(10607643/10000000),(15487692/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (23099/10000) (56797/20000) .defect [⟨(14481665/10000000),(18643334/10000000),(26859850/10000000)⟩,⟨(8676707/10000000),(10230005/10000000),(14854299/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[19]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[19]'(by decide)).beta (Fifteen.Seed.band14.val.signs[19]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band467
