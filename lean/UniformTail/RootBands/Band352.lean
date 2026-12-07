module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band352
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨132971/96000,11361/8000⟩, ⟨-4887919639/10000000000,-14663758917/32000000000⟩, (RationalRange.mk (-11205679809/10000000000) (-1215401169/1250000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (14681/5000) (69727/50000) .defect [⟨(22611842/10000000),(17770599/10000000),(47706408/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (14681/5000) (69727/50000) .defect [⟨(22537498/10000000),(17734492/10000000),(47424794/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (14681/5000) (69727/50000) .defect [⟨(22435573/10000000),(17606951/10000000),(47125977/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (14681/5000) (69727/50000) .defect [⟨(22333949/10000000),(17471253/10000000),(46827842/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (14681/5000) (69727/50000) .defect [⟨(22230995/10000000),(17335757/10000000),(46529338/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (14681/5000) (69727/50000) .defect [⟨(22125267/10000000),(17199294/10000000),(46229537/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (14681/5000) (69727/50000) .defect [⟨(22043335/10000000),(17083131/10000000),(45945434/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (14681/5000) (69727/50000) .defect [⟨(21936384/10000000),(16948132/10000000),(45645791/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (14681/5000) (69727/50000) .defect [⟨(21826914/10000000),(16812351/10000000),(45345003/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (14681/5000) (69727/50000) .defect [⟨(21717571/10000000),(16677884/10000000),(45044756/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (14681/5000) (69727/50000) .defect [⟨(21607079/10000000),(16543702/10000000),(44744228/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (14681/5000) (69727/50000) .defect [⟨(21398430/10000000),(16427868/10000000),(44255985/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (14681/5000) (69727/50000) .defect [⟨(21133953/10000000),(16293192/10000000),(43698519/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (14681/5000) (69727/50000) .defect [⟨(20867152/10000000),(16159757/10000000),(43134950/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[0]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[0]'(by decide)).beta (Fifteen.Seed.band11.val.signs[0]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band11.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band352
