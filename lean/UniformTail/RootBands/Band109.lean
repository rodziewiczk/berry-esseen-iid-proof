module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band109
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨35361/32000,27361/24000⟩, ⟨-2230590093/40000000000,-743530031/20000000000⟩, (RationalRange.mk (-3706079179/15000000000) (953436259/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (6014/3125) (86589/50000) .defect [⟨(3633888/10000000),(14958325/10000000),(15161463/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (6014/3125) (86589/50000) .defect [⟨(3659087/10000000),(14775492/10000000),(15244370/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (6014/3125) (86589/50000) .defect [⟨(3681875/10000000),(14487572/10000000),(15312317/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (6014/3125) (86589/50000) .defect [⟨(3702056/10000000),(14198454/10000000),(15365482/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (6014/3125) (86589/50000) .defect [⟨(3719456/10000000),(13908308/10000000),(15404064/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (6014/3125) (86589/50000) .defect [⟨(3733925/10000000),(13617307/10000000),(15428280/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (6014/3125) (86589/50000) .defect [⟨(3745335/10000000),(13325624/10000000),(15438363/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (6014/3125) (86589/50000) .defect [⟨(3753577/10000000),(13033434/10000000),(15434560/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (6014/3125) (86589/50000) .defect [⟨(3742123/10000000),(12715486/10000000),(15393772/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (6014/3125) (86589/50000) .defect [⟨(3743781/10000000),(12424576/10000000),(15363089/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (6014/3125) (86589/50000) .defect [⟨(3742060/10000000),(12144052/10000000),(15319298/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (6014/3125) (86589/50000) .defect [⟨(3724203/10000000),(11850476/10000000),(15245102/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (6014/3125) (86589/50000) .defect [⟨(3755872/10000000),(11685310/10000000),(15325710/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (6014/3125) (86589/50000) .defect [⟨(3750488/10000000),(11525741/10000000),(15266025/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band03.val.rho (Fifteen.Seed.band03.val.signs[13]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band03.val.rho (Fifteen.Seed.band03.val.signs[13]'(by decide)).beta (Fifteen.Seed.band03.val.signs[13]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band03.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band109
