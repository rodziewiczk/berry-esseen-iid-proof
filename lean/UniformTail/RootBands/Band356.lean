module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band356
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨132971/96000,11361/8000⟩, ⟨-14663758917/40000000000,-53767116029/160000000000⟩, (RationalRange.mk (-4944501957/5000000000) (-148470253/312500000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (279167/100000) (81771/50000) .defect [⟨(19212631/10000000),(20782916/10000000),(41998651/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (279167/100000) (81771/50000) .defect [⟨(19103101/10000000),(20320215/10000000),(41405892/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (279167/100000) (81771/50000) .defect [⟨(18951250/10000000),(19836169/10000000),(40781362/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (279167/100000) (81771/50000) .defect [⟨(18779025/10000000),(19350054/10000000),(40140321/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (279167/100000) (81771/50000) .defect [⟨(18616446/10000000),(18887590/10000000),(39502998/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (279167/100000) (81771/50000) .defect [⟨(18414013/10000000),(18414116/10000000),(38837115/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (279167/100000) (81771/50000) .defect [⟨(18193991/10000000),(17948676/10000000),(38157710/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (279167/100000) (81771/50000) .defect [⟨(17959781/10000000),(17485192/10000000),(37467282/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (279167/100000) (81771/50000) .defect [⟨(17712187/10000000),(17024102/10000000),(36766565/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (279167/100000) (81771/50000) .defect [⟨(17427880/10000000),(16546348/10000000),(36040489/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (279167/100000) (81771/50000) .defect [⟨(17156398/10000000),(16091751/10000000),(35321549/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (279167/100000) (81771/50000) .defect [⟨(16850861/10000000),(15622276/10000000),(34579177/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (279167/100000) (81771/50000) .defect [⟨(16329940/10000000),(15175842/10000000),(33437838/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (279167/100000) (81771/50000) .defect [⟨(15583888/10000000),(14716267/10000000),(31903261/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[4]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[4]'(by decide)).beta (Fifteen.Seed.band11.val.signs[4]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band11.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band356
