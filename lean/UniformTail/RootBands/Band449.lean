module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band449
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨-804197241/1600000000,-1876460229/4000000000⟩, (RationalRange.mk (-3097500173/2500000000) (-9187441979/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (312891/100000) (153907/100000) .defect [⟨(28005794/10000000),(20163331/10000000),(52327653/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (312891/100000) (153907/100000) .defect [⟨(27787214/10000000),(19903070/10000000),(51689928/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (312891/100000) (153907/100000) .defect [⟨(27538137/10000000),(19613373/10000000),(51038784/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (312891/100000) (153907/100000) .defect [⟨(27279087/10000000),(19320752/10000000),(50385619/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (312891/100000) (153907/100000) .defect [⟨(27043241/10000000),(19049032/10000000),(49748831/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (312891/100000) (153907/100000) .defect [⟨(26777816/10000000),(18760148/10000000),(49098907/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (312891/100000) (153907/100000) .defect [⟨(26503943/10000000),(18469331/10000000),(48447538/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (312891/100000) (153907/100000) .defect [⟨(26225850/10000000),(18179554/10000000),(47796985/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (312891/100000) (153907/100000) .defect [⟨(25973475/10000000),(17911844/10000000),(47163821/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (312891/100000) (153907/100000) .defect [⟨(25687139/10000000),(17624007/10000000),(46514732/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (312891/100000) (153907/100000) .defect [⟨(25397294/10000000),(17337526/10000000),(45866578/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (312891/100000) (153907/100000) .defect [⟨(25041913/10000000),(17052496/10000000),(45128525/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (312891/100000) (153907/100000) .defect [⟨(24337233/10000000),(16769011/10000000),(43877970/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (312891/100000) (153907/100000) .defect [⟨(23612367/10000000),(16488446/10000000),(42584439/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[1]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[1]'(by decide)).beta (Fifteen.Seed.band14.val.signs[1]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band449
