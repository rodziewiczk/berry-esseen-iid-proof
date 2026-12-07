module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band301
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨42083/32000,12961/9600⟩, ⟨-6780124047/80000000000,-2260041349/40000000000⟩, (RationalRange.mk (-7640995267/15000000000) (435232133/1875000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (23099/10000) (216537/100000) .defect [⟨(7867492/10000000),(19829819/10000000),(22585654/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (23099/10000) (216537/100000) .defect [⟨(8022941/10000000),(19353017/10000000),(22789134/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (23099/10000) (216537/100000) .defect [⟨(8185900/10000000),(18820067/10000000),(22953937/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (23099/10000) (216537/100000) .defect [⟨(8305482/10000000),(18254289/10000000),(23036322/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (23099/10000) (216537/100000) .defect [⟨(8404797/10000000),(17682220/10000000),(23062225/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (23099/10000) (216537/100000) .defect [⟨(8482776/10000000),(17105108/10000000),(23034217/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (23099/10000) (216537/100000) .defect [⟨(8538678/10000000),(16524186/10000000),(22954854/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (23099/10000) (216537/100000) .defect [⟨(8547520/10000000),(15915659/10000000),(22805453/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (23099/10000) (216537/100000) .defect [⟨(8558186/10000000),(15337777/10000000),(22631084/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (23099/10000) (216537/100000) .defect [⟨(8520332/10000000),(14752107/10000000),(22390875/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (23099/10000) (216537/100000) .defect [⟨(8542819/10000000),(14298919/10000000),(22302392/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (23099/10000) (216537/100000) .defect [⟨(8589130/10000000),(13945093/10000000),(22401211/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (23099/10000) (216537/100000) .defect [⟨(8588632/10000000),(13548930/10000000),(22430508/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (23099/10000) (216537/100000) .defect [⟨(8459315/10000000),(13161051/10000000),(22135746/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[13]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[13]'(by decide)).beta (Fifteen.Seed.band09.val.signs[13]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band09.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band301
