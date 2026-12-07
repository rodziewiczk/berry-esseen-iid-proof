module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band269
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨15361/12000,42083/32000⟩, ⟨-12948434427/160000000000,-4316144809/80000000000⟩, (RationalRange.mk (-1169050373/2500000000) (50664779/250000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (44271/20000) (103451/50000) .defect [⟨(7019662/10000000),(18932148/10000000),(21307907/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (44271/20000) (103451/50000) .defect [⟨(7144065/10000000),(18526933/10000000),(21493700/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (44271/20000) (103451/50000) .defect [⟨(7278090/10000000),(18045299/10000000),(21649334/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (44271/20000) (103451/50000) .defect [⟨(7373847/10000000),(17531212/10000000),(21729856/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (44271/20000) (103451/50000) .defect [⟨(7453420/10000000),(17011118/10000000),(21760912/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (44271/20000) (103451/50000) .defect [⟨(7515936/10000000),(16486064/10000000),(21744515/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (44271/20000) (103451/50000) .defect [⟨(7537544/10000000),(15931863/10000000),(21660812/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (44271/20000) (103451/50000) .defect [⟨(7564292/10000000),(15399996/10000000),(21555814/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (44271/20000) (103451/50000) .defect [⟨(7572762/10000000),(14872607/10000000),(21409348/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (44271/20000) (103451/50000) .defect [⟨(7539943/10000000),(14335421/10000000),(21202333/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (44271/20000) (103451/50000) .defect [⟨(7543628/10000000),(13889242/10000000),(21074382/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (44271/20000) (103451/50000) .defect [⟨(7584446/10000000),(13569328/10000000),(21169102/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (44271/20000) (103451/50000) .defect [⟨(7606760/10000000),(13232963/10000000),(21220212/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (44271/20000) (103451/50000) .defect [⟨(7474037/10000000),(12860010/10000000),(20922358/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[13]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[13]'(by decide)).beta (Fifteen.Seed.band08.val.signs[13]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band08.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band269
