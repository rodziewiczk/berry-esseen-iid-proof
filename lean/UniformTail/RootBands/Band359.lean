module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band359
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨132971/96000,11361/8000⟩, ⟨-43991276751/160000000000,-4887919639/20000000000⟩, (RationalRange.mk (-8733480603/10000000000) (-884114927/5000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (132357/50000) (182813/100000) .defect [⟨(15893331/10000000),(21617638/10000000),(36365833/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (132357/50000) (182813/100000) .defect [⟨(15897800/10000000),(21030049/10000000),(35945030/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (132357/50000) (182813/100000) .defect [⟨(15874882/10000000),(20441171/10000000),(35485983/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (132357/50000) (182813/100000) .defect [⟨(15818327/10000000),(19846043/10000000),(34986560/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (132357/50000) (182813/100000) .defect [⟨(15708594/10000000),(19228082/10000000),(34435356/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (132357/50000) (182813/100000) .defect [⟨(15594410/10000000),(18630214/10000000),(33867798/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (132357/50000) (182813/100000) .defect [⟨(15426756/10000000),(18009870/10000000),(33251678/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (132357/50000) (182813/100000) .defect [⟨(15236066/10000000),(17412931/10000000),(32609155/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (132357/50000) (182813/100000) .defect [⟨(15018700/10000000),(16817132/10000000),(31938793/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (132357/50000) (182813/100000) .defect [⟨(14753795/10000000),(16203866/10000000),(31227378/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (132357/50000) (182813/100000) .defect [⟨(14493083/10000000),(15615640/10000000),(30510622/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (132357/50000) (182813/100000) .defect [⟨(14188906/10000000),(15012851/10000000),(29756857/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (132357/50000) (182813/100000) .defect [⟨(13794023/10000000),(14415954/10000000),(28849986/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (132357/50000) (182813/100000) .defect [⟨(13038105/10000000),(13828168/10000000),(27260278/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[7]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[7]'(by decide)).beta (Fifteen.Seed.band11.val.signs[7]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band11.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band359
