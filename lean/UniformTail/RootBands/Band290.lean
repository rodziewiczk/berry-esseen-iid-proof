module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band290
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨42083/32000,12961/9600⟩, ⟨-15820289443/40000000000,-29380537537/80000000000⟩, (RationalRange.mk (-1428379531/1500000000) (-19792053223/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (67383/25000) (69727/50000) .defect [⟨(17502590/10000000),(18420928/10000000),(41080503/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (67383/25000) (69727/50000) .defect [⟨(17380160/10000000),(18166098/10000000),(40647575/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (67383/25000) (69727/50000) .defect [⟨(17275076/10000000),(17896255/10000000),(40225718/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (67383/25000) (69727/50000) .defect [⟨(17164888/10000000),(17632250/10000000),(39798751/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (67383/25000) (69727/50000) .defect [⟨(17048484/10000000),(17368536/10000000),(39365977/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (67383/25000) (69727/50000) .defect [⟨(16924905/10000000),(17104185/10000000),(38926807/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (67383/25000) (69727/50000) .defect [⟨(16796676/10000000),(16841385/10000000),(38483146/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (67383/25000) (69727/50000) .defect [⟨(16639501/10000000),(16558522/10000000),(38017649/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (67383/25000) (69727/50000) .defect [⟨(16500466/10000000),(16297310/10000000),(37564166/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (67383/25000) (69727/50000) .defect [⟨(16333568/10000000),(16016975/10000000),(37089762/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (67383/25000) (69727/50000) .defect [⟨(16183787/10000000),(15757047/10000000),(36626736/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (67383/25000) (69727/50000) .defect [⟨(16030104/10000000),(15498863/10000000),(36160065/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (67383/25000) (69727/50000) .defect [⟨(15665806/10000000),(15222876/10000000),(35315468/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (67383/25000) (69727/50000) .defect [⟨(15255728/10000000),(14967284/10000000),(34348770/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[2]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[2]'(by decide)).beta (Fifteen.Seed.band09.val.signs[2]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band09.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band290
