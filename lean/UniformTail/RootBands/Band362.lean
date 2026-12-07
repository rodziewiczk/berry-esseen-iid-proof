module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band362
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨132971/96000,11361/8000⟩, ⟨-14663758917/80000000000,-4887919639/32000000000⟩, (RationalRange.mk (-185406443/250000000) (151039239/2000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (255079/100000) (211719/100000) .defect [⟨(12688454/10000000),(21833246/10000000),(30654263/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (255079/100000) (211719/100000) .defect [⟨(12851592/10000000),(21211929/10000000),(30584124/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (255079/100000) (211719/100000) .defect [⟨(12950387/10000000),(20553882/10000000),(30425598/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (255079/100000) (211719/100000) .defect [⟨(13046755/10000000),(19917172/10000000),(30230199/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (255079/100000) (211719/100000) .defect [⟨(13081578/10000000),(19250693/10000000),(29957854/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (255079/100000) (211719/100000) .defect [⟨(13079326/10000000),(18577943/10000000),(29630563/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (255079/100000) (211719/100000) .defect [⟨(13046893/10000000),(17906221/10000000),(29256420/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (255079/100000) (211719/100000) .defect [⟨(12952051/10000000),(17209820/10000000),(28815277/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (255079/100000) (211719/100000) .defect [⟨(12855136/10000000),(16560913/10000000),(28352323/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (255079/100000) (211719/100000) .defect [⟨(12698764/10000000),(15889249/10000000),(27829055/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (255079/100000) (211719/100000) .defect [⟨(12513872/10000000),(15221449/10000000),(27268999/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (255079/100000) (211719/100000) .defect [⟨(12301976/10000000),(14558959/10000000),(26674613/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (255079/100000) (211719/100000) .defect [⟨(12066740/10000000),(13908359/10000000),(26049720/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (255079/100000) (211719/100000) .defect [⟨(11570964/10000000),(13339949/10000000),(24993938/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[10]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[10]'(by decide)).beta (Fifteen.Seed.band11.val.signs[10]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band11.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band362
