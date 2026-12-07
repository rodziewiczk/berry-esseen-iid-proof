module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band402
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨11361/8000,139693/96000⟩, ⟨5054996251/80000000000,15164988753/160000000000⟩, (RationalRange.mk (-4837567393/15000000000) (4740065213/7500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (56543/25000) (132357/50000) .defect [⟨(9267177/10000000),(21739600/10000000),(18807986/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (56543/25000) (132357/50000) .defect [⟨(9380804/10000000),(21620078/10000000),(19447725/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (56543/25000) (132357/50000) .defect [⟨(9310019/10000000),(21101361/10000000),(19980943/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (56543/25000) (132357/50000) .defect [⟨(9261819/10000000),(20594154/10000000),(20463726/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (56543/25000) (132357/50000) .defect [⟨(9378605/10000000),(20027814/10000000),(20819279/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (56543/25000) (132357/50000) .defect [⟨(9707597/10000000),(19626268/10000000),(21279300/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (56543/25000) (132357/50000) .defect [⟨(10045649/10000000),(19423369/10000000),(21948184/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (56543/25000) (132357/50000) .defect [⟨(10398925/10000000),(19208235/10000000),(22580346/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (56543/25000) (132357/50000) .defect [⟨(10667568/10000000),(18906160/10000000),(23103157/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (56543/25000) (132357/50000) .defect [⟨(10939145/10000000),(18591023/10000000),(23582100/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (56543/25000) (132357/50000) .defect [⟨(11152221/10000000),(18217855/10000000),(23973713/10000000)⟩,⟨(6841766/10000000),(10067411/10000000),(13968272/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (56543/25000) (132357/50000) .defect [⟨(11333332/10000000),(17811670/10000000),(24297999/10000000)⟩,⟨(6821960/10000000),(9744174/10000000),(13782804/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (56543/25000) (132357/50000) .defect [⟨(11480394/10000000),(17374490/10000000),(24554119/10000000)⟩,⟨(6775579/10000000),(9410208/10000000),(13533397/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (56543/25000) (132357/50000) .defect [⟨(11580777/10000000),(16910361/10000000),(24720379/10000000)⟩,⟨(6696446/10000000),(9066007/10000000),(13198857/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[18]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[18]'(by decide)).beta (Fifteen.Seed.band12.val.signs[18]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band12.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band402
