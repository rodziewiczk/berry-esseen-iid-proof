module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band173
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨22561/19200,19361/16000⟩, ⟨-5391533283/80000000000,-1797177761/40000000000⟩, (RationalRange.mk (-1691634527/5000000000) (1170812237/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (50521/25000) (187631/100000) .defect [⟨(4865403/10000000),(16582385/10000000),(17687543/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (50521/25000) (187631/100000) .defect [⟨(4953755/10000000),(16355957/10000000),(17858266/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (50521/25000) (187631/100000) .defect [⟨(5004917/10000000),(15974951/10000000),(17959921/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (50521/25000) (187631/100000) .defect [⟨(5049955/10000000),(15590685/10000000),(18033533/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (50521/25000) (187631/100000) .defect [⟨(5088404/10000000),(15203603/10000000),(18079752/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (50521/25000) (187631/100000) .defect [⟨(5119878/10000000),(14814149/10000000),(18099267/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (50521/25000) (187631/100000) .defect [⟨(5144068/10000000),(14422770/10000000),(18092796/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (50521/25000) (187631/100000) .defect [⟨(5129120/10000000),(13988034/10000000),(18023732/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (50521/25000) (187631/100000) .defect [⟨(5138093/10000000),(13594048/10000000),(17967801/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (50521/25000) (187631/100000) .defect [⟨(5139258/10000000),(13212432/10000000),(17888093/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (50521/25000) (187631/100000) .defect [⟨(5118787/10000000),(12820685/10000000),(17769613/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (50521/25000) (187631/100000) .defect [⟨(5161274/10000000),(12568901/10000000),(17815190/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (50521/25000) (187631/100000) .defect [⟨(5187378/10000000),(12328697/10000000),(17895795/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (50521/25000) (187631/100000) .defect [⟨(5129394/10000000),(12064580/10000000),(17730283/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[13]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[13]'(by decide)).beta (Fifteen.Seed.band05.val.signs[13]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band05.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band173
