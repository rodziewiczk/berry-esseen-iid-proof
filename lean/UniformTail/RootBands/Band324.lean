module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band324
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨12961/9600,132971/96000⟩, ⟨-7065129999/20000000000,-25905476663/80000000000⟩, (RationalRange.mk (-14070166583/15000000000) (-2803103953/6000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (67383/25000) (39681/25000) .defect [⟨(17460718/10000000),(20080269/10000000),(40009809/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (67383/25000) (39681/25000) .defect [⟨(17346773/10000000),(19630383/10000000),(39479511/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (67383/25000) (39681/25000) .defect [⟨(17245139/10000000),(19205848/10000000),(38953020/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (67383/25000) (39681/25000) .defect [⟨(17125992/10000000),(18779163/10000000),(38409754/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (67383/25000) (39681/25000) .defect [⟨(16969155/10000000),(18332136/10000000),(37836189/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (67383/25000) (39681/25000) .defect [⟨(16796725/10000000),(17893880/10000000),(37248222/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (67383/25000) (39681/25000) .defect [⟨(16635528/10000000),(17484565/10000000),(36664776/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (67383/25000) (39681/25000) .defect [⟨(16438955/10000000),(17057028/10000000),(36053852/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (67383/25000) (39681/25000) .defect [⟨(16229053/10000000),(16630152/10000000),(35430998/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (67383/25000) (39681/25000) .defect [⟨(16008131/10000000),(16205715/10000000),(34798021/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (67383/25000) (39681/25000) .defect [⟨(15776862/10000000),(15784068/10000000),(34155563/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (67383/25000) (39681/25000) .defect [⟨(15535940/10000000),(15365555/10000000),(33504244/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (67383/25000) (39681/25000) .defect [⟨(15079435/10000000),(14932176/10000000),(32482153/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (67383/25000) (39681/25000) .defect [⟨(14460805/10000000),(14521340/10000000),(31114500/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[4]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[4]'(by decide)).beta (Fifteen.Seed.band10.val.signs[4]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band10.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band324
