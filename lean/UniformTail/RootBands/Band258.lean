module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band258
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨15361/12000,42083/32000⟩, ⟨-30213013663/80000000000,-56109882517/160000000000⟩, (RationalRange.mk (-4484067629/5000000000) (-6329775113/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (132357/50000) (69727/50000) .defect [⟨(15797322/10000000),(17873873/10000000),(38954411/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (132357/50000) (69727/50000) .defect [⟨(15718996/10000000),(17670903/10000000),(38604845/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (132357/50000) (69727/50000) .defect [⟨(15658742/10000000),(17439978/10000000),(38267257/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (132357/50000) (69727/50000) .defect [⟨(15570849/10000000),(17193883/10000000),(37906786/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (132357/50000) (69727/50000) .defect [⟨(15477950/10000000),(16948289/10000000),(37540869/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (132357/50000) (69727/50000) .defect [⟨(15357484/10000000),(16682003/10000000),(37152454/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (132357/50000) (69727/50000) .defect [⟨(15254352/10000000),(16437133/10000000),(36775778/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (132357/50000) (69727/50000) .defect [⟨(15147454/10000000),(16193764/10000000),(36394857/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (132357/50000) (69727/50000) .defect [⟨(15036127/10000000),(15951209/10000000),(36009258/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (132357/50000) (69727/50000) .defect [⟨(14919796/10000000),(15708872/10000000),(35618610/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (132357/50000) (69727/50000) .defect [⟨(14800073/10000000),(15468174/10000000),(35224195/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (132357/50000) (69727/50000) .defect [⟨(14655170/10000000),(15209055/10000000),(34809569/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (132357/50000) (69727/50000) .defect [⟨(14390820/10000000),(14970741/10000000),(34124984/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (132357/50000) (69727/50000) .defect [⟨(14047331/10000000),(14726198/10000000),(33284021/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[2]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[2]'(by decide)).beta (Fifteen.Seed.band08.val.signs[2]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band08.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band258
