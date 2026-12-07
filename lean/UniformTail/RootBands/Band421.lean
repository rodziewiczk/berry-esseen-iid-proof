module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band421
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨139693/96000,71527/48000⟩, ⟨-57337212493/160000000000,-5212473863/16000000000⟩, (RationalRange.mk (-983579969/937500000) (-5534525443/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (288803/100000) (35599/20000) .defect [⟨(21702651/10000000),(22600143/10000000),(43869428/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (288803/100000) (35599/20000) .defect [⟨(21554951/10000000),(21989327/10000000),(43124733/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (288803/100000) (35599/20000) .defect [⟨(21376503/10000000),(21376433/10000000),(42356788/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (288803/100000) (35599/20000) .defect [⟨(21169007/10000000),(20762833/10000000),(41567602/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (288803/100000) (35599/20000) .defect [⟨(20933431/10000000),(20149219/10000000),(40758572/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (288803/100000) (35599/20000) .defect [⟨(20675477/10000000),(19539909/10000000),(39933785/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (288803/100000) (35599/20000) .defect [⟨(20355056/10000000),(18919446/10000000),(39069842/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (288803/100000) (35599/20000) .defect [⟨(20016337/10000000),(18310075/10000000),(38193614/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (288803/100000) (35599/20000) .defect [⟨(19683588/10000000),(17724532/10000000),(37319825/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (288803/100000) (35599/20000) .defect [⟨(19303715/10000000),(17122876/10000000),(36417054/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (288803/100000) (35599/20000) .defect [⟨(18880248/10000000),(16507645/10000000),(35487507/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (288803/100000) (35599/20000) .defect [⟨(18465223/10000000),(15916773/10000000),(34562248/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (288803/100000) (35599/20000) .defect [⟨(17752662/10000000),(15334771/10000000),(33165174/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (288803/100000) (35599/20000) .defect [⟨(16728537/10000000),(14743421/10000000),(31254857/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[5]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[5]'(by decide)).beta (Fifteen.Seed.band13.val.signs[5]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band13.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band421
