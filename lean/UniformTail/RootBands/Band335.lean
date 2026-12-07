module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band335
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨12961/9600,132971/96000⟩, ⟨-2355043333/80000000000,0⟩, (RationalRange.mk (-13281469177/30000000000) (36971/96000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (56543/25000) (23099/10000) .defect [⟨(6914441/10000000),(19573248/10000000),(19984356/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (56543/25000) (23099/10000) .defect [⟨(7125061/10000000),(19392572/10000000),(20370442/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (56543/25000) (23099/10000) .defect [⟨(7322175/10000000),(18857240/10000000),(20683064/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (56543/25000) (23099/10000) .defect [⟨(7504492/10000000),(18311472/10000000),(20926442/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (56543/25000) (23099/10000) .defect [⟨(7639579/10000000),(17727375/10000000),(21075919/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (56543/25000) (23099/10000) .defect [⟨(7778155/10000000),(17159324/10000000),(21183184/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (56543/25000) (23099/10000) .defect [⟨(7867576/10000000),(16558133/10000000),(21204903/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (56543/25000) (23099/10000) .defect [⟨(7933324/10000000),(15960354/10000000),(21168540/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (56543/25000) (23099/10000) .defect [⟨(8074456/10000000),(15551319/10000000),(21333211/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (56543/25000) (23099/10000) .defect [⟨(8196239/10000000),(15212304/10000000),(21604106/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (56543/25000) (23099/10000) .defect [⟨(8319045/10000000),(14874490/10000000),(21839070/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (56543/25000) (23099/10000) .defect [⟨(8388865/10000000),(14485416/10000000),(21992910/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (56543/25000) (23099/10000) .defect [⟨(8434612/10000000),(14075802/10000000),(22090426/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (56543/25000) (23099/10000) .defect [⟨(8211148/10000000),(13619186/10000000),(21623926/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[15]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[15]'(by decide)).beta (Fifteen.Seed.band10.val.signs[15]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band10.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band335
