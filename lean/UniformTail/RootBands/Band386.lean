module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band386
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨11361/8000,139693/96000⟩, ⟨-35384973757/80000000000,-65714951263/160000000000⟩, (RationalRange.mk (-3325058891/3000000000) (-10913849099/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (14681/5000) (149089/100000) .defect [⟨(23061588/10000000),(20115822/10000000),(47177752/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (14681/5000) (149089/100000) .defect [⟨(22856938/10000000),(19753137/10000000),(46529675/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (14681/5000) (149089/100000) .defect [⟨(22642821/10000000),(19395059/10000000),(45877283/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (14681/5000) (149089/100000) .defect [⟨(22449226/10000000),(19067854/10000000),(45239072/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (14681/5000) (149089/100000) .defect [⟨(22216603/10000000),(18717414/10000000),(44578355/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (14681/5000) (149089/100000) .defect [⟨(21975691/10000000),(18367979/10000000),(43914097/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (14681/5000) (149089/100000) .defect [⟨(21726889/10000000),(18019733/10000000),(43246535/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (14681/5000) (149089/100000) .defect [⟨(21470606/10000000),(17672859/10000000),(42575903/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (14681/5000) (149089/100000) .defect [⟨(21234042/10000000),(17348119/10000000),(41918867/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (14681/5000) (149089/100000) .defect [⟨(20938933/10000000),(16985218/10000000),(41227362/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (14681/5000) (149089/100000) .defect [⟨(20662554/10000000),(16643389/10000000),(40548769/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (14681/5000) (149089/100000) .defect [⟨(20380425/10000000),(16303661/10000000),(39868020/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (14681/5000) (149089/100000) .defect [⟨(19730934/10000000),(15966206/10000000),(38586674/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (14681/5000) (149089/100000) .defect [⟨(19022768/10000000),(15632061/10000000),(37190500/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[2]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[2]'(by decide)).beta (Fifteen.Seed.band12.val.signs[2]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band12.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band386
