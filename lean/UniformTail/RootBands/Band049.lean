module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band049
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨99361/96000,51361/48000⟩, ⟨1065736987/80000000000,1065736987/40000000000⟩, (RationalRange.mk (-1293264439/30000000000) (916960177/7500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (4209/2500) (86589/50000) .defect [⟨(2555168/10000000),(13267962/10000000),(10260232/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (4209/2500) (86589/50000) .defect [⟨(2542761/10000000),(13191443/10000000),(10318999/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (4209/2500) (86589/50000) .defect [⟨(2513335/10000000),(13027751/10000000),(10373873/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (4209/2500) (86589/50000) .defect [⟨(2484138/10000000),(12865070/10000000),(10424844/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (4209/2500) (86589/50000) .defect [⟨(2470900/10000000),(12749530/10000000),(10513469/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (4209/2500) (86589/50000) .defect [⟨(2462029/10000000),(12672036/10000000),(10630563/10000000)⟩,⟨(1421220/10000000),(6460409/10000000),(6298697/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (4209/2500) (86589/50000) .defect [⟨(2452877/10000000),(12592368/10000000),(10744204/10000000)⟩,⟨(1422874/10000000),(6395978/10000000),(6372724/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (4209/2500) (86589/50000) .defect [⟨(2443465/10000000),(12510562/10000000),(10854329/10000000)⟩,⟨(1433797/10000000),(6331110/10000000),(6442961/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (4209/2500) (86589/50000) .defect [⟨(2433817/10000000),(12426655/10000000),(10960880/10000000)⟩,⟨(1449027/10000000),(6265846/10000000),(6511678/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (4209/2500) (86589/50000) .defect [⟨(2423954/10000000),(12340683/10000000),(11063804/10000000)⟩,⟨(1461923/10000000),(6200230/10000000),(6556149/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (4209/2500) (86589/50000) .defect [⟨(2413899/10000000),(12252686/10000000),(11164179/10000000)⟩,⟨(1472851/10000000),(6134302/10000000),(6581596/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (4209/2500) (86589/50000) .defect [⟨(2403678/10000000),(12162704/10000000),(11264251/10000000)⟩,⟨(1483531/10000000),(6068106/10000000),(6604839/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (4209/2500) (86589/50000) .defect [⟨(2393314/10000000),(12070778/10000000),(11360370/10000000)⟩,⟨(1493954/10000000),(6001682/10000000),(6625877/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (4209/2500) (86589/50000) .defect [⟨(2382832/10000000),(11976952/10000000),(11378428/10000000)⟩,⟨(1497523/10000000),(5935073/10000000),(6585875/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band01.val.rho (Fifteen.Seed.band01.val.signs[17]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band01.val.rho (Fifteen.Seed.band01.val.signs[17]'(by decide)).beta (Fifteen.Seed.band01.val.signs[17]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band01.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band049
