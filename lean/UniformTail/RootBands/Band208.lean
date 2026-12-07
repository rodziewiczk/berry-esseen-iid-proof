module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band208
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨19361/16000,119527/96000⟩, ⟨0,482095951/20000000000⟩, (RationalRange.mk (-23527/96000) (8772739991/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (98633/50000) (103451/50000) .defect [⟨(4699268/10000000),(17009286/10000000),(15234576/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (98633/50000) (103451/50000) .defect [⟨(4671248/10000000),(16802746/10000000),(15486319/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (98633/50000) (103451/50000) .defect [⟨(4608740/10000000),(16420635/10000000),(15729655/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (98633/50000) (103451/50000) .defect [⟨(4544302/10000000),(16033319/10000000),(15938648/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (98633/50000) (103451/50000) .defect [⟨(4557016/10000000),(15613696/10000000),(16086363/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (98633/50000) (103451/50000) .defect [⟨(4629354/10000000),(15215277/10000000),(16225966/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (98633/50000) (103451/50000) .defect [⟨(4679115/10000000),(14801497/10000000),(16314326/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (98633/50000) (103451/50000) .defect [⟨(4777871/10000000),(14543557/10000000),(16551862/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (98633/50000) (103451/50000) .defect [⟨(4877656/10000000),(14333476/10000000),(16838788/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (98633/50000) (103451/50000) .defect [⟨(4969827/10000000),(14107976/10000000),(17095716/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (98633/50000) (103451/50000) .defect [⟨(5053732/10000000),(13867710/10000000),(17322202/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (98633/50000) (103451/50000) .defect [⟨(5107902/10000000),(13586584/10000000),(17494088/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (98633/50000) (103451/50000) .defect [⟨(5173691/10000000),(13327069/10000000),(17658873/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (98633/50000) (103451/50000) .defect [⟨(5159385/10000000),(13030681/10000000),(17613395/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[16]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[16]'(by decide)).beta (Fifteen.Seed.band06.val.signs[16]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band06.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band208
