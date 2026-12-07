module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band464
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨0,268065747/8000000000⟩, (RationalRange.mk (-3361/6400) (1476312591/2500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (245443/100000) (67383/25000) .defect [⟨(9722427/10000000),(22401879/10000000),(22395760/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (245443/100000) (67383/25000) .defect [⟨(10088507/10000000),(22071432/10000000),(23071873/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (245443/100000) (67383/25000) .defect [⟨(10505859/10000000),(21476347/10000000),(23610118/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (245443/100000) (67383/25000) .defect [⟨(10897640/10000000),(20859414/10000000),(24038783/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (245443/100000) (67383/25000) .defect [⟨(11256766/10000000),(20223654/10000000),(24362552/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (245443/100000) (67383/25000) .defect [⟨(11538226/10000000),(19541331/10000000),(24559218/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (245443/100000) (67383/25000) .defect [⟨(11783851/10000000),(18859669/10000000),(24667635/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (245443/100000) (67383/25000) .defect [⟨(12065607/10000000),(18343289/10000000),(24938546/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (245443/100000) (67383/25000) .defect [⟨(12410047/10000000),(18013578/10000000),(25470137/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (245443/100000) (67383/25000) .defect [⟨(12677865/10000000),(17614100/10000000),(25896458/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (245443/100000) (67383/25000) .defect [⟨(12865559/10000000),(17152972/10000000),(26217021/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (245443/100000) (67383/25000) .defect [⟨(13034842/10000000),(16685796/10000000),(26472487/10000000)⟩,⟨(6989627/10000000),(9054871/10000000),(14348084/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (245443/100000) (67383/25000) .defect [⟨(13112209/10000000),(16152878/10000000),(26616441/10000000)⟩,⟨(6887804/10000000),(8654256/10000000),(13980624/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (245443/100000) (67383/25000) .geometry [⟨(13071881/10000000),(15593877/10000000),(26560310/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[16]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[16]'(by decide)).beta (Fifteen.Seed.band14.val.signs[16]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band464
