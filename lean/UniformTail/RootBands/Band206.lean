module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band206
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨19361/16000,119527/96000⟩, ⟨-482095951/10000000000,-482095951/20000000000⟩, (RationalRange.mk (-5071700503/15000000000) (1175864713/6000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (103451/50000) (98633/50000) .defect [⟨(5015670/10000000),(17250152/10000000),(17598318/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (103451/50000) (98633/50000) .defect [⟨(5091370/10000000),(16961126/10000000),(17782305/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (103451/50000) (98633/50000) .defect [⟨(5181287/10000000),(16558269/10000000),(17954642/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (103451/50000) (98633/50000) .defect [⟨(5242667/10000000),(16124686/10000000),(18065595/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (103451/50000) (98633/50000) .defect [⟨(5295640/10000000),(15687038/10000000),(18141494/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (103451/50000) (98633/50000) .defect [⟨(5339561/10000000),(15245942/10000000),(18183280/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (103451/50000) (98633/50000) .defect [⟨(5373918/10000000),(14802014/10000000),(18191944/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (103451/50000) (98633/50000) .defect [⟨(5398314/10000000),(14355875/10000000),(18168514/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (103451/50000) (98633/50000) .defect [⟨(5391561/10000000),(13883329/10000000),(18090718/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (103451/50000) (98633/50000) .defect [⟨(5430786/10000000),(13516654/10000000),(18074538/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (103451/50000) (98633/50000) .defect [⟨(5501860/10000000),(13283599/10000000),(18247893/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (103451/50000) (98633/50000) .defect [⟨(5541686/10000000),(13012147/10000000),(18366937/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (103451/50000) (98633/50000) .defect [⟨(5572165/10000000),(12730048/10000000),(18455990/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (103451/50000) (98633/50000) .defect [⟨(5523385/10000000),(12437329/10000000),(18305976/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[14]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[14]'(by decide)).beta (Fifteen.Seed.band06.val.signs[14]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band06.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band206
