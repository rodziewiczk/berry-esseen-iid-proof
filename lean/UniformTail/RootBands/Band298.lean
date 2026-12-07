module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band298
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨42083/32000,12961/9600⟩, ⟨-6780124047/40000000000,-2260041349/16000000000⟩, (RationalRange.mk (-780302357/1200000000) (516832069/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (77/32) (98633/50000) .defect [⟨(10356126/10000000),(20251702/10000000),(27698479/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (77/32) (98633/50000) .defect [⟨(10470082/10000000),(19711998/10000000),(27663351/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (77/32) (98633/50000) .defect [⟨(10561702/10000000),(19166327/10000000),(27576401/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (77/32) (98633/50000) .defect [⟨(10603846/10000000),(18589415/10000000),(27418175/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (77/32) (98633/50000) .defect [⟨(10649392/10000000),(18035294/10000000),(27236071/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (77/32) (98633/50000) .defect [⟨(10647138/10000000),(17454320/10000000),(26990071/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (77/32) (98633/50000) .defect [⟨(10620271/10000000),(16870451/10000000),(26701851/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (77/32) (98633/50000) .defect [⟨(10572420/10000000),(16288002/10000000),(26376369/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (77/32) (98633/50000) .defect [⟨(10502399/10000000),(15726283/10000000),(26014430/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (77/32) (98633/50000) .defect [⟨(10385770/10000000),(15141991/10000000),(25598171/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (77/32) (98633/50000) .defect [⟨(10272315/10000000),(14582468/10000000),(25168634/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (77/32) (98633/50000) .defect [⟨(10117252/10000000),(14005488/10000000),(24691383/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (77/32) (98633/50000) .defect [⟨(9942717/10000000),(13432083/10000000),(24184989/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (77/32) (98633/50000) .defect [⟨(9544789/10000000),(12884167/10000000),(23186041/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[10]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[10]'(by decide)).beta (Fifteen.Seed.band09.val.signs[10]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band09.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band298
