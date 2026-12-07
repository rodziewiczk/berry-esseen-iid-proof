module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band129
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨27361/24000,22561/19200⟩, ⟨-309660951/1000000000,-722542219/2500000000⟩, (RationalRange.mk (-20215453159/30000000000) (-8408735881/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (23099/10000) (64909/50000) .defect [⟨(9979014/10000000),(15150276/10000000),(30416985/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (23099/10000) (64909/50000) .defect [⟨(9968905/10000000),(15122868/10000000),(30317508/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (23099/10000) (64909/50000) .defect [⟨(9932364/10000000),(15026890/10000000),(30190888/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (23099/10000) (64909/50000) .defect [⟨(9920255/10000000),(14924606/10000000),(30087438/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (23099/10000) (64909/50000) .defect [⟨(9907158/10000000),(14822429/10000000),(29982024/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (23099/10000) (64909/50000) .defect [⟨(9876496/10000000),(14701088/10000000),(29858350/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (23099/10000) (64909/50000) .defect [⟨(9861451/10000000),(14599188/10000000),(29749123/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (23099/10000) (64909/50000) .defect [⟨(9845446/10000000),(14497418/10000000),(29638020/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (23099/10000) (64909/50000) .defect [⟨(9812052/10000000),(14376775/10000000),(29508942/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (23099/10000) (64909/50000) .defect [⟨(9794156/10000000),(14275331/10000000),(29394194/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (23099/10000) (64909/50000) .defect [⟨(9751398/10000000),(14146436/10000000),(29254207/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (23099/10000) (64909/50000) .defect [⟨(9723289/10000000),(14045368/10000000),(29113004/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (23099/10000) (64909/50000) .defect [⟨(9644838/10000000),(13944471/10000000),(28834016/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (23099/10000) (64909/50000) .defect [⟨(9549555/10000000),(13825215/10000000),(28536971/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band04.val.rho (Fifteen.Seed.band04.val.signs[1]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band04.val.rho (Fifteen.Seed.band04.val.signs[1]'(by decide)).beta (Fifteen.Seed.band04.val.signs[1]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band04.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band129
