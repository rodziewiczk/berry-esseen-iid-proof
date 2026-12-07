module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band200
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨19361/16000,119527/96000⟩, ⟨-482095951/2500000000,-3374671657/20000000000⟩, (RationalRange.mk (-435825473/750000000) (-2111031191/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (56543/25000) (4209/2500) .defect [⟨(8644005/10000000),(17907201/10000000),(26066771/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (56543/25000) (4209/2500) .defect [⟨(8660860/10000000),(17532161/10000000),(25956291/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (56543/25000) (4209/2500) .defect [⟨(8688619/10000000),(17145270/10000000),(25841071/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (56543/25000) (4209/2500) .defect [⟨(8684150/10000000),(16732181/10000000),(25679777/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (56543/25000) (4209/2500) .defect [⟨(8691065/10000000),(16343726/10000000),(25515915/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (56543/25000) (4209/2500) .defect [⟨(8666687/10000000),(15930997/10000000),(25309098/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (56543/25000) (4209/2500) .defect [⟨(8631541/10000000),(15517959/10000000),(25080067/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (56543/25000) (4209/2500) .defect [⟨(8587073/10000000),(15109897/10000000),(24830941/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (56543/25000) (4209/2500) .defect [⟨(8532815/10000000),(14714931/10000000),(24561950/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (56543/25000) (4209/2500) .defect [⟨(8460848/10000000),(14312066/10000000),(24266251/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (56543/25000) (4209/2500) .defect [⟨(8389327/10000000),(13921389/10000000),(23961524/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (56543/25000) (4209/2500) .defect [⟨(8295476/10000000),(13517859/10000000),(23626832/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (56543/25000) (4209/2500) .defect [⟨(8188296/10000000),(13111397/10000000),(23271099/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (56543/25000) (4209/2500) .defect [⟨(7920005/10000000),(12714117/10000000),(22484953/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[8]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[8]'(by decide)).beta (Fifteen.Seed.band06.val.signs[8]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band06.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band200
