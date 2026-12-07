module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band234
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨119527/96000,15361/12000⟩, ⟨-12288072093/80000000000,-4096024031/32000000000⟩, (RationalRange.mk (-16652650819/30000000000) (-85671797/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (56543/25000) (182813/100000) .defect [⟨(8307372/10000000),(18651818/10000000),(24711364/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (56543/25000) (182813/100000) .defect [⟨(8358638/10000000),(18209801/10000000),(24679542/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (56543/25000) (182813/100000) .defect [⟨(8418275/10000000),(17751241/10000000),(24631185/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (56543/25000) (182813/100000) .defect [⟨(8463588/10000000),(17289630/10000000),(24545798/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (56543/25000) (182813/100000) .defect [⟨(8472197/10000000),(16801080/10000000),(24404078/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (56543/25000) (182813/100000) .defect [⟨(8488254/10000000),(16335480/10000000),(24249666/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (56543/25000) (182813/100000) .defect [⟨(8466742/10000000),(15843541/10000000),(24041693/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (56543/25000) (182813/100000) .defect [⟨(8431727/10000000),(15352519/10000000),(23804222/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (56543/25000) (182813/100000) .defect [⟨(8381674/10000000),(14876278/10000000),(23537034/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (56543/25000) (182813/100000) .defect [⟨(8318496/10000000),(14404380/10000000),(23242976/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (56543/25000) (182813/100000) .defect [⟨(8241748/10000000),(13933744/10000000),(22922608/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (56543/25000) (182813/100000) .defect [⟨(8130236/10000000),(13441922/10000000),(22557475/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (56543/25000) (182813/100000) .defect [⟨(8027273/10000000),(12975258/10000000),(22187848/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (56543/25000) (182813/100000) .defect [⟨(7738354/10000000),(12490715/10000000),(21385448/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[10]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[10]'(by decide)).beta (Fifteen.Seed.band07.val.signs[10]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band07.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band234
