module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band459
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨-268065747/1600000000,-268065747/2000000000⟩, (RationalRange.mk (-8222326571/10000000000) (2274160341/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (67383/25000) (7369/3125) .defect [⟨(15247104/10000000),(23912305/10000000),(32658854/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (67383/25000) (7369/3125) .defect [⟨(15539352/10000000),(23189776/10000000),(32655150/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (67383/25000) (7369/3125) .defect [⟨(15779276/10000000),(22450469/10000000),(32556585/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (67383/25000) (7369/3125) .defect [⟨(15964881/10000000),(21697244/10000000),(32370129/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (67383/25000) (7369/3125) .defect [⟨(16062893/10000000),(20908102/10000000),(32082029/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (67383/25000) (7369/3125) .defect [⟨(16097980/10000000),(20105199/10000000),(31714803/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (67383/25000) (7369/3125) .defect [⟨(16085519/10000000),(19302521/10000000),(31283327/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (67383/25000) (7369/3125) .defect [⟨(16012184/10000000),(18491579/10000000),(30783874/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (67383/25000) (7369/3125) .defect [⟨(15862294/10000000),(17684881/10000000),(30210990/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (67383/25000) (7369/3125) .defect [⟨(15656430/10000000),(16876739/10000000),(29580482/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (67383/25000) (7369/3125) .defect [⟨(15374000/10000000),(16051243/10000000),(28882741/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (67383/25000) (7369/3125) .defect [⟨(15128822/10000000),(15309634/10000000),(28207748/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (67383/25000) (7369/3125) .defect [⟨(14986466/10000000),(14764233/10000000),(28046566/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (67383/25000) (7369/3125) .defect [⟨(14439629/10000000),(14195300/10000000),(27239732/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[11]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[11]'(by decide)).beta (Fifteen.Seed.band14.val.signs[11]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band459
