module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band192
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨19361/16000,119527/96000⟩, ⟨-482095951/1250000000,-1446287853/4000000000⟩, (RationalRange.mk (-1567564067/1875000000) (-5574993307/7500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (250261/100000) (5/4) .defect [⟨(13705736/10000000),(15747967/10000000),(36736789/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (250261/100000) (5/4) .defect [⟨(13684772/10000000),(15726028/10000000),(36613015/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (250261/100000) (5/4) .defect [⟨(13663067/10000000),(15702584/10000000),(36488216/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (250261/100000) (5/4) .defect [⟨(13622655/10000000),(15622331/10000000),(36347220/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (250261/100000) (5/4) .defect [⟨(13599490/10000000),(15543097/10000000),(36220429/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (250261/100000) (5/4) .defect [⟨(13545671/10000000),(15433365/10000000),(36067387/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (250261/100000) (5/4) .defect [⟨(13521076/10000000),(15354291/10000000),(35938667/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (250261/100000) (5/4) .defect [⟨(13495778/10000000),(15275274/10000000),(35808991/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (250261/100000) (5/4) .defect [⟨(13452127/10000000),(15178385/10000000),(35663494/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (250261/100000) (5/4) .defect [⟨(13425446/10000000),(15099528/10000000),(35531959/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (250261/100000) (5/4) .defect [⟨(13378559/10000000),(15020740/10000000),(35354734/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (250261/100000) (5/4) .defect [⟨(13262775/10000000),(14913281/10000000),(35060957/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (250261/100000) (5/4) .defect [⟨(13174677/10000000),(14834701/10000000),(34789378/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (250261/100000) (5/4) .defect [⟨(13068445/10000000),(14738723/10000000),(34501182/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[0]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[0]'(by decide)).beta (Fifteen.Seed.band06.val.signs[0]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band06.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band192
