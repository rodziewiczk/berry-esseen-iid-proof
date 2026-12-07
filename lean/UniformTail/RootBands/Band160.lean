module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band160
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨22561/19200,19361/16000⟩, ⟨-1797177761/5000000000,-5391533283/16000000000⟩, (RationalRange.mk (-7703539253/10000000000) (-6884636361/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (245443/100000) (5/4) .defect [⟨(12059149/10000000),(15301632/10000000),(34192975/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (245443/100000) (5/4) .defect [⟨(12044669/10000000),(15281937/10000000),(34095706/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (245443/100000) (5/4) .defect [⟨(12029622/10000000),(15261058/10000000),(33997520/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (245443/100000) (5/4) .defect [⟨(11996823/10000000),(15202986/10000000),(33882891/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (245443/100000) (5/4) .defect [⟨(11980658/10000000),(15130694/10000000),(33782920/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (245443/100000) (5/4) .defect [⟨(11963942/10000000),(15058468/10000000),(33682066/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (245443/100000) (5/4) .defect [⟨(11946677/10000000),(14986310/10000000),(33580338/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (245443/100000) (5/4) .defect [⟨(11902037/10000000),(14885322/10000000),(33453560/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (245443/100000) (5/4) .defect [⟨(11883692/10000000),(14813360/10000000),(33350138/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (245443/100000) (5/4) .defect [⟨(11864815/10000000),(14741476/10000000),(33245873/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (245443/100000) (5/4) .defect [⟨(11804478/10000000),(14651553/10000000),(33065937/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (245443/100000) (5/4) .defect [⟨(11737263/10000000),(14579863/10000000),(32842397/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (245443/100000) (5/4) .defect [⟨(11669534/10000000),(14508259/10000000),(32617555/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (245443/100000) (5/4) .defect [⟨(11575854/10000000),(14409568/10000000),(32368314/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[0]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[0]'(by decide)).beta (Fifteen.Seed.band05.val.signs[0]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band05.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band160
