module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band044
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨99361/96000,51361/48000⟩, ⟨-1065736987/20000000000,-3197210961/80000000000⟩, (RationalRange.mk (-258719789/1500000000) (-185571049/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (35599/20000) (81771/50000) .defect [⟨(2732035/10000000),(13105661/10000000),(13006150/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (35599/20000) (81771/50000) .defect [⟨(2729692/10000000),(13022800/10000000),(13047176/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (35599/20000) (81771/50000) .defect [⟨(2736908/10000000),(12861346/10000000),(13083742/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (35599/20000) (81771/50000) .defect [⟨(2743526/10000000),(12699585/10000000),(13115866/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (35599/20000) (81771/50000) .defect [⟨(2730486/10000000),(12503538/10000000),(13110243/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (35599/20000) (81771/50000) .defect [⟨(2735820/10000000),(12341180/10000000),(13133679/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (35599/20000) (81771/50000) .defect [⟨(2740474/10000000),(12178614/10000000),(13152739/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (35599/20000) (81771/50000) .defect [⟨(2744422/10000000),(12015875/10000000),(13167450/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (35599/20000) (81771/50000) .defect [⟨(2747644/10000000),(11852996/10000000),(13177842/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (35599/20000) (81771/50000) .defect [⟨(2750120/10000000),(11690014/10000000),(13183948/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (35599/20000) (81771/50000) .defect [⟨(2751832/10000000),(11526963/10000000),(13185801/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (35599/20000) (81771/50000) .defect [⟨(2752764/10000000),(11369180/10000000),(13183437/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (35599/20000) (81771/50000) .defect [⟨(2752901/10000000),(11213413/10000000),(13176893/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (35599/20000) (81771/50000) .defect [⟨(2735778/10000000),(11057622/10000000),(13078884/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band01.val.rho (Fifteen.Seed.band01.val.signs[12]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band01.val.rho (Fifteen.Seed.band01.val.signs[12]'(by decide)).beta (Fifteen.Seed.band01.val.signs[12]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band01.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band044
