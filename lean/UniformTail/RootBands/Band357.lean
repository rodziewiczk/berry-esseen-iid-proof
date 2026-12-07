module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band357
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨132971/96000,11361/8000⟩, ⟨-53767116029/160000000000,-4887919639/16000000000⟩, (RationalRange.mk (-2380171937/2500000000) (-3697599343/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (274349/100000) (4209/2500) .defect [⟨(18154971/10000000),(21194619/10000000),(40200447/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (274349/100000) (4209/2500) .defect [⟨(18047999/10000000),(20654781/10000000),(39616199/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (274349/100000) (4209/2500) .defect [⟨(17945429/10000000),(20137999/10000000),(39027384/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (274349/100000) (4209/2500) .defect [⟨(17796385/10000000),(19599658/10000000),(38400507/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (274349/100000) (4209/2500) .defect [⟨(17623008/10000000),(19059207/10000000),(37751449/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (274349/100000) (4209/2500) .defect [⟨(17429457/10000000),(18520144/10000000),(37083706/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (274349/100000) (4209/2500) .defect [⟨(17216681/10000000),(17998110/10000000),(36398507/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (274349/100000) (4209/2500) .defect [⟨(16985690/10000000),(17481324/10000000),(35697026/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (274349/100000) (4209/2500) .defect [⟨(16739408/10000000),(16968554/10000000),(34981619/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (274349/100000) (4209/2500) .defect [⟨(16448994/10000000),(16436066/10000000),(34233571/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (274349/100000) (4209/2500) .defect [⟨(16171734/10000000),(15930205/10000000),(33491021/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (274349/100000) (4209/2500) .defect [⟨(15854396/10000000),(15407446/10000000),(32718963/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (274349/100000) (4209/2500) .defect [⟨(15339438/10000000),(14891722/10000000),(31598737/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (274349/100000) (4209/2500) .defect [⟨(14570785/10000000),(14382413/10000000),(29999230/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[5]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[5]'(by decide)).beta (Fifteen.Seed.band11.val.signs[5]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band11.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band357
