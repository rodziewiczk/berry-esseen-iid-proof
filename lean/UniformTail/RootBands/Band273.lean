module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band273
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨15361/12000,42083/32000⟩, ⟨4316144809/160000000000,4316144809/80000000000⟩, (RationalRange.mk (-2600302861/10000000000) (2093905647/5000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (103451/50000) (56543/25000) .defect [⟨(6182831/10000000),(18854286/10000000),(16396888/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (103451/50000) (56543/25000) .defect [⟨(6187600/10000000),(18668679/10000000),(16771112/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (103451/50000) (56543/25000) .defect [⟨(6109015/10000000),(18222899/10000000),(17097935/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (103451/50000) (56543/25000) .defect [⟨(6048350/10000000),(17792186/10000000),(17400770/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (103451/50000) (56543/25000) .defect [⟨(5990882/10000000),(17304318/10000000),(17606252/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (103451/50000) (56543/25000) .defect [⟨(6107979/10000000),(16851907/10000000),(17798234/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (103451/50000) (56543/25000) .defect [⟨(6284862/10000000),(16593396/10000000),(18167674/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (103451/50000) (56543/25000) .defect [⟨(6439571/10000000),(16369412/10000000),(18569360/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (103451/50000) (56543/25000) .defect [⟨(6583380/10000000),(16122491/10000000),(18930790/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (103451/50000) (56543/25000) .defect [⟨(6714872/10000000),(15853485/10000000),(19251040/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (103451/50000) (56543/25000) .defect [⟨(6832822/10000000),(15563342/10000000),(19529364/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (103451/50000) (56543/25000) .defect [⟨(6936189/10000000),(15253108/10000000),(19765174/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (103451/50000) (56543/25000) .geometry [⟨(7024121/10000000),(14923935/10000000),(19958023/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (103451/50000) (56543/25000) .geometry [⟨(7028358/10000000),(14559950/10000000),(19968584/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[17]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[17]'(by decide)).beta (Fifteen.Seed.band08.val.signs[17]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band08.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band273
