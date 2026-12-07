module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band079
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨51361/48000,35361/32000⟩, ⟨-2592989997/160000000000,0⟩, (RationalRange.mk (-1370538611/10000000000) (3361/32000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (35599/20000) (86589/50000) .defect [⟨(2786398/10000000),(13726721/10000000),(11985999/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (35599/20000) (86589/50000) .defect [⟨(2767410/10000000),(13607719/10000000),(12072665/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (35599/20000) (86589/50000) .defect [⟨(2726646/10000000),(13378384/10000000),(12150172/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (35599/20000) (86589/50000) .defect [⟨(2685668/10000000),(13147843/10000000),(12218524/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (35599/20000) (86589/50000) .defect [⟨(2644530/10000000),(12916189/10000000),(12277743/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (35599/20000) (86589/50000) .defect [⟨(2603286/10000000),(12683517/10000000),(12327864/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (35599/20000) (86589/50000) .defect [⟨(2561992/10000000),(12449921/10000000),(12368936/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (35599/20000) (86589/50000) .defect [⟨(2556240/10000000),(12215965/10000000),(12401022/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (35599/20000) (86589/50000) .defect [⟨(2576038/10000000),(12016809/10000000),(12454349/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (35599/20000) (86589/50000) .defect [⟨(2609622/10000000),(11897622/10000000),(12590486/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (35599/20000) (86589/50000) .defect [⟨(2641879/10000000),(11774612/10000000),(12718216/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (35599/20000) (86589/50000) .defect [⟨(2672730/10000000),(11647896/10000000),(12837456/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (35599/20000) (86589/50000) .defect [⟨(2680789/10000000),(11480649/10000000),(12912289/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (35599/20000) (86589/50000) .defect [⟨(2687745/10000000),(11352706/10000000),(12908967/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band02.val.rho (Fifteen.Seed.band02.val.signs[15]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band02.val.rho (Fifteen.Seed.band02.val.signs[15]'(by decide)).beta (Fifteen.Seed.band02.val.signs[15]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band02.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band079
