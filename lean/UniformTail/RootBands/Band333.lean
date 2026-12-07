module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band333
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨12961/9600,132971/96000⟩, ⟨-7065129999/80000000000,-2355043333/40000000000⟩, (RationalRange.mk (-8260245791/15000000000) (491151871/1875000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (7369/3125) (44271/20000) .defect [⟨(8674649/10000000),(20466502/10000000),(23662668/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (7369/3125) (44271/20000) .defect [⟨(8895854/10000000),(20007404/10000000),(23923626/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (7369/3125) (44271/20000) .defect [⟨(9060813/10000000),(19418629/10000000),(24068938/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (7369/3125) (44271/20000) .defect [⟨(9228133/10000000),(18845264/10000000),(24168601/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (7369/3125) (44271/20000) .defect [⟨(9344298/10000000),(18238632/10000000),(24180949/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (7369/3125) (44271/20000) .defect [⟨(9433932/10000000),(17625448/10000000),(24131942/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (7369/3125) (44271/20000) .defect [⟨(9470309/10000000),(16982306/10000000),(24003586/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (7369/3125) (44271/20000) .defect [⟨(9504749/10000000),(16360580/10000000),(23841654/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (7369/3125) (44271/20000) .defect [⟨(9483220/10000000),(15720058/10000000),(23605217/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (7369/3125) (44271/20000) .defect [⟨(9437692/10000000),(15100766/10000000),(23323316/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (7369/3125) (44271/20000) .defect [⟨(9469363/10000000),(14645573/10000000),(23260688/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (7369/3125) (44271/20000) .defect [⟨(9512337/10000000),(14265424/10000000),(23345546/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (7369/3125) (44271/20000) .defect [⟨(9501949/10000000),(13840345/10000000),(23354037/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (7369/3125) (44271/20000) .defect [⟨(9313898/10000000),(13397996/10000000),(22987160/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[13]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[13]'(by decide)).beta (Fifteen.Seed.band10.val.signs[13]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band10.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band333
