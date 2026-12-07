module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band370
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨132971/96000,11361/8000⟩, ⟨4887919639/80000000000,14663758917/160000000000⟩, (RationalRange.mk (-2920864199/10000000000) (118307071/200000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (216537/100000) (255079/100000) .defect [⟨(8447912/10000000),(20912216/10000000),(17921226/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (216537/100000) (255079/100000) .defect [⟨(8556905/10000000),(20834135/10000000),(18511395/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (216537/100000) (255079/100000) .defect [⟨(8497230/10000000),(20360142/10000000),(19008722/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (216537/100000) (255079/100000) .defect [⟨(8424916/10000000),(19868517/10000000),(19434187/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (216537/100000) (255079/100000) .defect [⟨(8440426/10000000),(19372091/10000000),(19793179/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (216537/100000) (255079/100000) .defect [⟨(8713140/10000000),(19020932/10000000),(20248939/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (216537/100000) (255079/100000) .defect [⟨(9034415/10000000),(18858887/10000000),(20893486/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (216537/100000) (255079/100000) .defect [⟨(9317190/10000000),(18641747/10000000),(21463249/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (216537/100000) (255079/100000) .defect [⟨(9550846/10000000),(18364486/10000000),(21951669/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (216537/100000) (255079/100000) .defect [⟨(9790366/10000000),(18077250/10000000),(22402626/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (216537/100000) (255079/100000) .defect [⟨(9978147/10000000),(17734903/10000000),(22772351/10000000)⟩,⟨(6135541/10000000),(9717393/10000000),(13126129/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (216537/100000) (255079/100000) .defect [⟨(10139477/10000000),(17362194/10000000),(23081154/10000000)⟩,⟨(6127954/10000000),(9421602/10000000),(12969963/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (216537/100000) (255079/100000) .defect [⟨(10272578/10000000),(16960861/10000000),(23328250/10000000)⟩,⟨(6099734/10000000),(9116103/10000000),(12759413/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (216537/100000) (255079/100000) .geometry [⟨(10352990/10000000),(16532846/10000000),(23465217/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[18]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[18]'(by decide)).beta (Fifteen.Seed.band11.val.signs[18]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band11.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band370
