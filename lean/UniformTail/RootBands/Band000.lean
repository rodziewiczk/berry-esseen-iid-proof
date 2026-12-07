module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band000
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨1,99361/96000⟩, ⟨-1517409239/10000000000,-4552227717/32000000000⟩, (RationalRange.mk (-9211117397/30000000000) (-8494407187/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (6014/3125) (69727/50000) .defect [⟨(3995150/10000000),(12197043/10000000),(17190127/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (6014/3125) (69727/50000) .defect [⟨(3995528/10000000),(12192782/10000000),(17187322/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (6014/3125) (69727/50000) .defect [⟨(3979486/10000000),(12160751/10000000),(17159038/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (6014/3125) (69727/50000) .defect [⟨(3979813/10000000),(12156458/10000000),(17156005/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (6014/3125) (69727/50000) .defect [⟨(3980115/10000000),(12152049/10000000),(17152852/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (6014/3125) (69727/50000) .defect [⟨(3978658/10000000),(12147527/10000000),(17140975/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (6014/3125) (69727/50000) .defect [⟨(3973709/10000000),(12142891/10000000),(17111765/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (6014/3125) (69727/50000) .defect [⟨(3968730/10000000),(12138144/10000000),(17082411/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (6014/3125) (69727/50000) .defect [⟨(3963722/10000000),(12129592/10000000),(17052917/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (6014/3125) (69727/50000) .defect [⟨(3958685/10000000),(12105225/10000000),(17023283/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (6014/3125) (69727/50000) .defect [⟨(3953619/10000000),(12080867/10000000),(16993512/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (6014/3125) (69727/50000) .defect [⟨(3948526/10000000),(12056519/10000000),(16963605/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (6014/3125) (69727/50000) .defect [⟨(3943405/10000000),(12032179/10000000),(16933564/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (6014/3125) (69727/50000) .defect [⟨(3938257/10000000),(12007849/10000000),(16903391/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[0]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[0]'(by decide)).beta (Fifteen.Seed.band00.val.signs[0]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band00.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band000
