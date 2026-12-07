module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band303
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨42083/32000,12961/9600⟩, ⟨-2260041349/80000000000,0⟩, (RationalRange.mk (-2432580391/6000000000) (3361/9600)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (44271/20000) (56543/25000) .defect [⟨(6269750/10000000),(18981419/10000000),(19082895/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (44271/20000) (56543/25000) .defect [⟨(6434808/10000000),(18786625/10000000),(19440372/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (44271/20000) (56543/25000) .defect [⟨(6602551/10000000),(18278448/10000000),(19732935/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (44271/20000) (56543/25000) .defect [⟨(6756896/10000000),(17760140/10000000),(19963867/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (44271/20000) (56543/25000) .defect [⟨(6871306/10000000),(17207438/10000000),(20111439/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (44271/20000) (56543/25000) .defect [⟨(6994172/10000000),(16674546/10000000),(20227141/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (44271/20000) (56543/25000) .defect [⟨(7072110/10000000),(16107975/10000000),(20262949/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (44271/20000) (56543/25000) .defect [⟨(7130302/10000000),(15544123/10000000),(20246852/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (44271/20000) (56543/25000) .defect [⟨(7231527/10000000),(15126981/10000000),(20385017/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (44271/20000) (56543/25000) .defect [⟨(7366668/10000000),(14830361/10000000),(20672429/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (44271/20000) (56543/25000) .defect [⟨(7458071/10000000),(14490760/10000000),(20887713/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (44271/20000) (56543/25000) .defect [⟨(7553070/10000000),(14154753/10000000),(21074138/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (44271/20000) (56543/25000) .defect [⟨(7602826/10000000),(13774012/10000000),(21188134/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (44271/20000) (56543/25000) .defect [⟨(7448390/10000000),(13373700/10000000),(20816240/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[15]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[15]'(by decide)).beta (Fifteen.Seed.band09.val.signs[15]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band09.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band303
