module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band291
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨42083/32000,12961/9600⟩, ⟨-29380537537/80000000000,-6780124047/20000000000⟩, (RationalRange.mk (-13794908131/15000000000) (-16670594359/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (132357/50000) (149089/100000) .defect [⟨(16664875/10000000),(18951247/10000000),(39582231/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (132357/50000) (149089/100000) .defect [⟨(16579964/10000000),(18632900/10000000),(39146543/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (132357/50000) (149089/100000) .defect [⟨(16485232/10000000),(18296380/10000000),(38700476/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (132357/50000) (149089/100000) .defect [⟨(16355896/10000000),(17936482/10000000),(38226236/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (132357/50000) (149089/100000) .defect [⟨(16241265/10000000),(17608559/10000000),(37760073/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (132357/50000) (149089/100000) .defect [⟨(16119012/10000000),(17285632/10000000),(37285868/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (132357/50000) (149089/100000) .defect [⟨(15964133/10000000),(16941699/10000000),(36785710/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (132357/50000) (149089/100000) .defect [⟨(15825181/10000000),(16620266/10000000),(36294961/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (132357/50000) (149089/100000) .defect [⟨(15654951/10000000),(16279011/10000000),(35779602/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (132357/50000) (149089/100000) .defect [⟨(15500670/10000000),(15959857/10000000),(35273904/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (132357/50000) (149089/100000) .defect [⟨(15316476/10000000),(15622024/10000000),(34744849/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (132357/50000) (149089/100000) .defect [⟨(15126069/10000000),(15286409/10000000),(34209644/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (132357/50000) (149089/100000) .defect [⟨(14785415/10000000),(14972220/10000000),(33357983/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (132357/50000) (149089/100000) .defect [⟨(14300111/10000000),(14641093/10000000),(32241063/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[3]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[3]'(by decide)).beta (Fifteen.Seed.band09.val.signs[3]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band09.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band291
