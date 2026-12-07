module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band240
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨119527/96000,15361/12000⟩, ⟨0,4096024031/160000000000⟩, (RationalRange.mk (-3361/12000) (9909509761/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (103451/50000) (216537/100000) .defect [⟨(5265489/10000000),(17852573/10000000),(16228066/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (103451/50000) (216537/100000) .defect [⟨(5252804/10000000),(17628047/10000000),(16546683/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (103451/50000) (216537/100000) .defect [⟨(5178766/10000000),(17196313/10000000),(16821138/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (103451/50000) (216537/100000) .defect [⟨(5131553/10000000),(16732258/10000000),(17027536/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (103451/50000) (216537/100000) .defect [⟨(5231414/10000000),(16288789/10000000),(17218704/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (103451/50000) (216537/100000) .defect [⟨(5299280/10000000),(15813299/10000000),(17343051/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (103451/50000) (216537/100000) .defect [⟨(5383443/10000000),(15372189/10000000),(17457401/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (103451/50000) (216537/100000) .defect [⟨(5501941/10000000),(15072889/10000000),(17707820/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (103451/50000) (216537/100000) .defect [⟨(5622860/10000000),(14835145/10000000),(18026675/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (103451/50000) (216537/100000) .defect [⟨(5733569/10000000),(14579132/10000000),(18309715/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (103451/50000) (216537/100000) .defect [⟨(5811058/10000000),(14279348/10000000),(18533141/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (103451/50000) (216537/100000) .defect [⟨(5898861/10000000),(13990660/10000000),(18743254/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (103451/50000) (216537/100000) .defect [⟨(5974231/10000000),(13696268/10000000),(18916262/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (103451/50000) (216537/100000) .defect [⟨(5960133/10000000),(13361184/10000000),(18875749/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[16]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[16]'(by decide)).beta (Fifteen.Seed.band07.val.signs[16]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band07.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band240
