module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band371
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨132971/96000,11361/8000⟩, ⟨14663758917/160000000000,4887919639/40000000000⟩, (RationalRange.mk (-2233920217/10000000000) (804713041/1250000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (211719/100000) (32487/12500) .defect [⟨(8899084/10000000),(21131814/10000000),(17175241/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (211719/100000) (32487/12500) .defect [⟨(9040321/10000000),(21139327/10000000),(17769736/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (211719/100000) (32487/12500) .defect [⟨(9008366/10000000),(20708722/10000000),(18301662/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (211719/100000) (32487/12500) .defect [⟨(8944087/10000000),(20249483/10000000),(18748460/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (211719/100000) (32487/12500) .defect [⟨(8953052/10000000),(19966417/10000000),(19312788/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (211719/100000) (32487/12500) .defect [⟨(8978339/10000000),(19851834/10000000),(20022428/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (211719/100000) (32487/12500) .defect [⟨(9268677/10000000),(19678377/10000000),(20658905/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (211719/100000) (32487/12500) .defect [⟨(9547480/10000000),(19470665/10000000),(21243753/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (211719/100000) (32487/12500) .defect [⟨(9814235/10000000),(19232305/10000000),(21777319/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (211719/100000) (32487/12500) .defect [⟨(10059216/10000000),(18959085/10000000),(22252786/10000000)⟩,⟨(6647044/10000000),(10570976/10000000),(13591576/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (211719/100000) (32487/12500) .defect [⟨(10286527/10000000),(18657841/10000000),(22673981/10000000)⟩,⟨(6669114/10000000),(10300754/10000000),(13511483/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (211719/100000) (32487/12500) .defect [⟨(10458642/10000000),(18301101/10000000),(23013622/10000000)⟩,⟨(6667783/10000000),(10016159/10000000),(13370403/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (211719/100000) (32487/12500) .defect [⟨(10604901/10000000),(17915862/10000000),(23294474/10000000)⟩,⟨(6645593/10000000),(9720897/10000000),(13176905/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (211719/100000) (32487/12500) .defect [⟨(10719683/10000000),(17503796/10000000),(23507337/10000000)⟩,⟨(6573208/10000000),(9416333/10000000),(12843265/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[19]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[19]'(by decide)).beta (Fifteen.Seed.band11.val.signs[19]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band11.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band371
