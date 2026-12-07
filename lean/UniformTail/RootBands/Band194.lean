module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band194
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨19361/16000,119527/96000⟩, ⟨-3374671657/10000000000,-6267247363/20000000000⟩, (RationalRange.mk (-23363054489/30000000000) (-685600321/1200000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (245443/100000) (33659/25000) .defect [⟨(12551068/10000000),(16693936/10000000),(34367790/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (245443/100000) (33659/25000) .defect [⟨(12503970/10000000),(16560888/10000000),(34136608/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (245443/100000) (33659/25000) .defect [⟨(12473858/10000000),(16373908/10000000),(33917868/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (245443/100000) (33659/25000) .defect [⟨(12412017/10000000),(16163326/10000000),(33669418/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (245443/100000) (33659/25000) .defect [⟨(12356793/10000000),(15963424/10000000),(33424592/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (245443/100000) (33659/25000) .defect [⟨(12316792/10000000),(15783058/10000000),(33190841/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (245443/100000) (33659/25000) .defect [⟨(12242003/10000000),(15570127/10000000),(32925125/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (245443/100000) (33659/25000) .defect [⟨(12177592/10000000),(15371637/10000000),(32666452/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (245443/100000) (33659/25000) .defect [⟨(12110306/10000000),(15173763/10000000),(32403466/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (245443/100000) (33659/25000) .defect [⟨(12028092/10000000),(14964048/10000000),(32125878/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (245443/100000) (33659/25000) .defect [⟨(11972923/10000000),(14785718/10000000),(31869788/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (245443/100000) (33659/25000) .defect [⟨(11897281/10000000),(14589762/10000000),(31594447/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (245443/100000) (33659/25000) .defect [⟨(11727501/10000000),(14383397/10000000),(31115363/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (245443/100000) (33659/25000) .defect [⟨(11516396/10000000),(14189071/10000000),(30520379/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[2]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[2]'(by decide)).beta (Fifteen.Seed.band06.val.signs[2]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band06.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band194
