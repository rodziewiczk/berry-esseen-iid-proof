module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band358
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨132971/96000,11361/8000⟩, ⟨-4887919639/16000000000,-43991276751/160000000000⟩, (RationalRange.mk (-9135713097/10000000000) (-2705186903/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (67383/25000) (86589/50000) .defect [⟨(17020291/10000000),(21452623/10000000),(38295325/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (67383/25000) (86589/50000) .defect [⟨(16976799/10000000),(20895800/10000000),(37783224/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (67383/25000) (86589/50000) .defect [⟨(16908890/10000000),(20339138/10000000),(37241283/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (67383/25000) (86589/50000) .defect [⟨(16783409/10000000),(19753866/10000000),(36648429/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (67383/25000) (86589/50000) .defect [⟨(16632574/10000000),(19168521/10000000),(36028279/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (67383/25000) (86589/50000) .defect [⟨(16457390/10000000),(18583948/10000000),(35382648/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (67383/25000) (86589/50000) .defect [⟨(16261316/10000000),(18009749/10000000),(34714835/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (67383/25000) (86589/50000) .defect [⟨(16040584/10000000),(17448290/10000000),(34023128/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (67383/25000) (86589/50000) .defect [⟨(15799098/10000000),(16889224/10000000),(33310854/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (67383/25000) (86589/50000) .defect [⟨(15513672/10000000),(16313269/10000000),(32563068/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (67383/25000) (86589/50000) .defect [⟨(15235163/10000000),(15761819/10000000),(31814298/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (67383/25000) (86589/50000) .defect [⟨(14916539/10000000),(15196013/10000000),(31033387/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (67383/25000) (86589/50000) .defect [⟨(14444658/10000000),(14636713/10000000),(29982514/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (67383/25000) (86589/50000) .defect [⟨(13670530/10000000),(14083852/10000000),(28356754/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[6]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[6]'(by decide)).beta (Fifteen.Seed.band11.val.signs[6]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band11.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band358
