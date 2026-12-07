module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band064
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨51361/48000,35361/32000⟩, ⟨-2592989997/10000000000,-7778969991/32000000000⟩, (RationalRange.mk (-83900581/156250000) (-4880356649/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (216537/100000) (64909/50000) .defect [⟨(7287036/10000000),(13726134/10000000),(25296367/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (216537/100000) (64909/50000) .defect [⟨(7285201/10000000),(13715939/10000000),(25266537/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (216537/100000) (64909/50000) .defect [⟨(7283198/10000000),(13705292/10000000),(25236248/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (216537/100000) (64909/50000) .defect [⟨(7265859/10000000),(13674018/10000000),(25187846/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (216537/100000) (64909/50000) .defect [⟨(7263523/10000000),(13662502/10000000),(25156665/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (216537/100000) (64909/50000) .defect [⟨(7261021/10000000),(13625686/10000000),(25125033/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (216537/100000) (64909/50000) .defect [⟨(7258354/10000000),(13579172/10000000),(25092954/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (216537/100000) (64909/50000) .defect [⟨(7255521/10000000),(13532696/10000000),(25060431/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (216537/100000) (64909/50000) .defect [⟨(7252523/10000000),(13486259/10000000),(25027466/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (216537/100000) (64909/50000) .defect [⟨(7233595/10000000),(13439862/10000000),(24940797/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (216537/100000) (64909/50000) .defect [⟨(7212094/10000000),(13393505/10000000),(24845463/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (216537/100000) (64909/50000) .defect [⟨(7175409/10000000),(13327278/10000000),(24732168/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (216537/100000) (64909/50000) .defect [⟨(7153619/10000000),(13281020/10000000),(24635868/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (216537/100000) (64909/50000) .defect [⟨(7131691/10000000),(13234803/10000000),(24539100/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band02.val.rho (Fifteen.Seed.band02.val.signs[0]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band02.val.rho (Fifteen.Seed.band02.val.signs[0]'(by decide)).beta (Fifteen.Seed.band02.val.signs[0]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band02.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band064
