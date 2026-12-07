module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band294
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨42083/32000,12961/9600⟩, ⟨-2260041349/8000000000,-20340372141/80000000000⟩, (RationalRange.mk (-24403348097/30000000000) (-2073789991/7500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (255079/100000) (4209/2500) .defect [⟨(14000211/10000000),(20010949/10000000),(34686814/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (255079/100000) (4209/2500) .defect [⟨(13981254/10000000),(19530888/10000000),(34325092/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (255079/100000) (4209/2500) .defect [⟨(13941502/10000000),(19047553/10000000),(33934383/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (255079/100000) (4209/2500) .defect [⟨(13885076/10000000),(18565172/10000000),(33519098/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (255079/100000) (4209/2500) .defect [⟨(13784755/10000000),(18057784/10000000),(33059639/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (255079/100000) (4209/2500) .defect [⟨(13692886/10000000),(17575755/10000000),(32596841/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (255079/100000) (4209/2500) .defect [⟨(13558989/10000000),(17075518/10000000),(32093287/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (255079/100000) (4209/2500) .defect [⟨(13432727/10000000),(16611647/10000000),(31587196/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (255079/100000) (4209/2500) .defect [⟨(13269125/10000000),(16129375/10000000),(31045404/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (255079/100000) (4209/2500) .defect [⟨(13090056/10000000),(15648612/10000000),(30484924/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (255079/100000) (4209/2500) .defect [⟨(12897603/10000000),(15171073/10000000),(29907789/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (255079/100000) (4209/2500) .defect [⟨(12692583/10000000),(14697275/10000000),(29315014/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (255079/100000) (4209/2500) .defect [⟨(12408348/10000000),(14227733/10000000),(28569522/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (255079/100000) (4209/2500) .defect [⟨(11841315/10000000),(13744115/10000000),(27263012/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[6]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[6]'(by decide)).beta (Fifteen.Seed.band09.val.signs[6]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band09.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band294
