module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band390
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨11361/8000,139693/96000⟩, ⟨-5054996251/16000000000,-45494966259/160000000000⟩, (RationalRange.mk (-14428976107/15000000000) (-248834387/937500000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (279167/100000) (182813/100000) .defect [⟨(18724399/10000000),(22268512/10000000),(40168114/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (279167/100000) (182813/100000) .defect [⟨(18677340/10000000),(21665892/10000000),(39594154/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (279167/100000) (182813/100000) .defect [⟨(18573882/10000000),(21039794/10000000),(38971777/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (279167/100000) (182813/100000) .defect [⟨(18463814/10000000),(20432339/10000000),(38335142/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (279167/100000) (182813/100000) .defect [⟨(18295636/10000000),(19800692/10000000),(37652353/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (279167/100000) (182813/100000) .defect [⟨(18103117/10000000),(19173058/10000000),(36946457/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (279167/100000) (182813/100000) .defect [⟨(17879973/10000000),(18548914/10000000),(36214432/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (279167/100000) (182813/100000) .defect [⟨(17604748/10000000),(17922261/10000000),(35443565/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (279167/100000) (182813/100000) .defect [⟨(17333110/10000000),(17320145/10000000),(34669793/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (279167/100000) (182813/100000) .defect [⟨(17013476/10000000),(16701810/10000000),(33861021/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (279167/100000) (182813/100000) .defect [⟨(16672274/10000000),(16087683/10000000),(33034360/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (279167/100000) (182813/100000) .defect [⟨(16315643/10000000),(15482120/10000000),(32193984/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (279167/100000) (182813/100000) .defect [⟨(15792522/10000000),(14884198/10000000),(31081466/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (279167/100000) (182813/100000) .defect [⟨(14890663/10000000),(14275920/10000000),(29323896/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[6]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[6]'(by decide)).beta (Fifteen.Seed.band12.val.signs[6]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band12.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band390
