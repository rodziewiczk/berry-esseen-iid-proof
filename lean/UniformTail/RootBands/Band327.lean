module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band327
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨12961/9600,132971/96000⟩, ⟨-21195389997/80000000000,-2355043333/10000000000⟩, (RationalRange.mk (-24743427781/30000000000) (-222640229/1200000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (32487/12500) (35599/20000) .defect [⟨(14471176/10000000),(20951442/10000000),(34717276/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (32487/12500) (35599/20000) .defect [⟨(14503160/10000000),(20421528/10000000),(34372052/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (32487/12500) (35599/20000) .defect [⟨(14454144/10000000),(19837264/10000000),(33948173/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (32487/12500) (35599/20000) .defect [⟨(14408697/10000000),(19277944/10000000),(33510864/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (32487/12500) (35599/20000) .defect [⟨(14336159/10000000),(18715360/10000000),(33038963/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (32487/12500) (35599/20000) .defect [⟨(14214561/10000000),(18129711/10000000),(32518124/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (32487/12500) (35599/20000) .defect [⟨(14097385/10000000),(17570017/10000000),(31988516/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (32487/12500) (35599/20000) .defect [⟨(13931392/10000000),(17004663/10000000),(31412784/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (32487/12500) (35599/20000) .defect [⟨(13744994/10000000),(16444759/10000000),(30812446/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (32487/12500) (35599/20000) .defect [⟨(13540762/10000000),(15889301/10000000),(30190155/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (32487/12500) (35599/20000) .defect [⟨(13292047/10000000),(15314991/10000000),(29527534/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (32487/12500) (35599/20000) .defect [⟨(13052868/10000000),(14768376/10000000),(28863797/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (32487/12500) (35599/20000) .defect [⟨(12725998/10000000),(14205961/10000000),(28071222/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (32487/12500) (35599/20000) .defect [⟨(12088775/10000000),(13671403/10000000),(26630100/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[7]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[7]'(by decide)).beta (Fifteen.Seed.band10.val.signs[7]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band10.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band327
