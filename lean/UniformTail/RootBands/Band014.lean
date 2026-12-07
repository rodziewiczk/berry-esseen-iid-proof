module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band014
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨1,99361/96000⟩, ⟨-1517409239/80000000000,-1517409239/160000000000⟩, (RationalRange.mk (-2172381137/30000000000) (95442163/6000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (4209/2500) (81771/50000) .defect [⟨(2030845/10000000),(11810080/10000000),(10105758/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (4209/2500) (81771/50000) .defect [⟨(2026528/10000000),(11782787/10000000),(10131654/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (4209/2500) (81771/50000) .defect [⟨(2011409/10000000),(11687705/10000000),(10156271/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (4209/2500) (81771/50000) .defect [⟨(1996302/10000000),(11592495/10000000),(10179607/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (4209/2500) (81771/50000) .defect [⟨(1981211/10000000),(11497164/10000000),(10201660/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (4209/2500) (81771/50000) .defect [⟨(1966137/10000000),(11401719/10000000),(10222430/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (4209/2500) (81771/50000) .defect [⟨(1951085/10000000),(11306165/10000000),(10241914/10000000)⟩,⟨(1162351/10000000),(5651800/10000000),(6004084/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (4209/2500) (81771/50000) .defect [⟨(1936057/10000000),(11210510/10000000),(10260112/10000000)⟩,⟨(1161042/10000000),(5594493/10000000),(6022289/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (4209/2500) (81771/50000) .defect [⟨(1921056/10000000),(11114759/10000000),(10277026/10000000)⟩,⟨(1159744/10000000),(5537174/10000000),(6040100/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (4209/2500) (81771/50000) .defect [⟨(1906087/10000000),(11018921/10000000),(10292654/10000000)⟩,⟨(1157165/10000000),(5479853/10000000),(6043903/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (4209/2500) (81771/50000) .defect [⟨(1891151/10000000),(10923000/10000000),(10306997/10000000)⟩,⟨(1153781/10000000),(5422534/10000000),(6039231/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (4209/2500) (81771/50000) .defect [⟨(1876637/10000000),(10828697/10000000),(10320466/10000000)⟩,⟨(1150528/10000000),(5366349/10000000),(6034419/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (4209/2500) (81771/50000) .defect [⟨(1871873/10000000),(10766978/10000000),(10363422/10000000)⟩,⟨(1156385/10000000),(5331251/10000000),(6050451/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (4209/2500) (81771/50000) .defect [⟨(1867617/10000000),(10716420/10000000),(10360761/10000000)⟩,⟨(1158693/10000000),(5296333/10000000),(6031280/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[14]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[14]'(by decide)).beta (Fifteen.Seed.band00.val.signs[14]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band00.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band014
