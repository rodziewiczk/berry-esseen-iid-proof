module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band178
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨22561/19200,19361/16000⟩, ⟨1797177761/40000000000,5391533283/80000000000⟩, (RationalRange.mk (-1170812237/10000000000) (1691634527/5000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (182813/100000) (211719/100000) .defect [⟨(4793744/10000000),(17011260/10000000),(13402348/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (182813/100000) (211719/100000) .defect [⟨(4798818/10000000),(16903398/10000000),(13655623/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (182813/100000) (211719/100000) .defect [⟨(4756485/10000000),(16597610/10000000),(13907245/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (182813/100000) (211719/100000) .defect [⟨(4701200/10000000),(16276631/10000000),(14119466/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (182813/100000) (211719/100000) .defect [⟨(4689832/10000000),(16070428/10000000),(14417561/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (182813/100000) (211719/100000) .defect [⟨(4669276/10000000),(15932875/10000000),(14765187/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (182813/100000) (211719/100000) .defect [⟨(4677067/10000000),(15820426/10000000),(15133166/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (182813/100000) (211719/100000) .defect [⟨(4650252/10000000),(15656430/10000000),(15441710/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (182813/100000) (211719/100000) .defect [⟨(4668005/10000000),(15479643/10000000),(15729932/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (182813/100000) (211719/100000) .defect [⟨(4769028/10000000),(15313085/10000000),(16019474/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (182813/100000) (211719/100000) .defect [⟨(4847257/10000000),(15111898/10000000),(16265236/10000000)⟩,⟨(3114532/10000000),(7910488/10000000),(9312150/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (182813/100000) (211719/100000) .defect [⟨(4920659/10000000),(14899075/10000000),(16489215/10000000)⟩,⟨(3135721/10000000),(7750708/10000000),(9302078/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (182813/100000) (211719/100000) .defect [⟨(4988793/10000000),(14675059/10000000),(16691053/10000000)⟩,⟨(3153632/10000000),(7588031/10000000),(9277291/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (182813/100000) (211719/100000) .geometry [⟨(5023825/10000000),(14440327/10000000),(16772162/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[18]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[18]'(by decide)).beta (Fifteen.Seed.band05.val.signs[18]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band05.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band178
