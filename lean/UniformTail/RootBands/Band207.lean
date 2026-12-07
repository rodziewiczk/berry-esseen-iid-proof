module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band207
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨19361/16000,119527/96000⟩, ⟨-482095951/20000000000,0⟩, (RationalRange.mk (-8772739991/30000000000) (23527/96000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (50521/25000) (50521/25000) .defect [⟨(4550810/10000000),(16612425/10000000),(15972632/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (50521/25000) (50521/25000) .defect [⟨(4604425/10000000),(16673730/10000000),(16224360/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (50521/25000) (50521/25000) .defect [⟨(4541170/10000000),(16253379/10000000),(16413220/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (50521/25000) (50521/25000) .defect [⟨(4623792/10000000),(15853635/10000000),(16592138/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (50521/25000) (50521/25000) .defect [⟨(4678866/10000000),(15422722/10000000),(16710036/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (50521/25000) (50521/25000) .defect [⟨(4726173/10000000),(14987452/10000000),(16793701/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (50521/25000) (50521/25000) .defect [⟨(4765058/10000000),(14548452/10000000),(16843949/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (50521/25000) (50521/25000) .defect [⟨(4795050/10000000),(14111055/10000000),(16861805/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (50521/25000) (50521/25000) .defect [⟨(4869119/10000000),(13793611/10000000),(16984593/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (50521/25000) (50521/25000) .defect [⟨(4955191/10000000),(13564737/10000000),(17217185/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (50521/25000) (50521/25000) .defect [⟨(5032496/10000000),(13329933/10000000),(17418900/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (50521/25000) (50521/25000) .defect [⟨(5079984/10000000),(13057361/10000000),(17565971/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (50521/25000) (50521/25000) .defect [⟨(5117997/10000000),(12772534/10000000),(17682109/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (50521/25000) (50521/25000) .defect [⟨(5025578/10000000),(12502127/10000000),(17343117/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[15]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[15]'(by decide)).beta (Fifteen.Seed.band06.val.signs[15]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band06.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band207
