module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band260
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨15361/12000,42083/32000⟩, ⟨-12948434427/40000000000,-47477592899/160000000000⟩, (RationalRange.mk (-8316988619/10000000000) (-4457357739/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (255079/100000) (153907/100000) .defect [⟨(14235098/10000000),(18745764/10000000),(35998435/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (255079/100000) (153907/100000) .defect [⟨(14182687/10000000),(18398392/10000000),(35637254/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (255079/100000) (153907/100000) .defect [⟨(14119751/10000000),(18035539/10000000),(35261897/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (255079/100000) (153907/100000) .defect [⟨(14045380/10000000),(17671913/10000000),(34872096/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (255079/100000) (153907/100000) .defect [⟨(13962164/10000000),(17310084/10000000),(34470289/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (255079/100000) (153907/100000) .defect [⟨(13845886/10000000),(16932869/10000000),(34037982/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (255079/100000) (153907/100000) .defect [⟨(13743726/10000000),(16586281/10000000),(33612287/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (255079/100000) (153907/100000) .defect [⟨(13631569/10000000),(16239754/10000000),(33174673/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (255079/100000) (153907/100000) .defect [⟨(13489164/10000000),(15874142/10000000),(32709747/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (255079/100000) (153907/100000) .defect [⟨(13360971/10000000),(15531297/10000000),(32252170/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (255079/100000) (153907/100000) .defect [⟨(13202951/10000000),(15169689/10000000),(31768080/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (255079/100000) (153907/100000) .defect [⟨(13059284/10000000),(14830562/10000000),(31291806/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (255079/100000) (153907/100000) .defect [⟨(12788673/10000000),(14473830/10000000),(30582366/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (255079/100000) (153907/100000) .defect [⟨(12348103/10000000),(14113091/10000000),(29517047/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[4]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[4]'(by decide)).beta (Fifteen.Seed.band08.val.signs[4]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band08.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band260
