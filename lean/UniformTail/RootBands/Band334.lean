module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band334
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨12961/9600,132971/96000⟩, ⟨-2355043333/40000000000,-2355043333/80000000000⟩, (RationalRange.mk (-14935837123/30000000000) (4873686263/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (23099/10000) (56543/25000) .defect [⟨(7668367/10000000),(19772814/10000000),(21608077/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (23099/10000) (56543/25000) .defect [⟨(7908104/10000000),(19681460/10000000),(21961251/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (23099/10000) (56543/25000) .defect [⟨(8080752/10000000),(19105193/10000000),(22193330/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (23099/10000) (56543/25000) .defect [⟨(8260796/10000000),(18544808/10000000),(22380115/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (23099/10000) (56543/25000) .defect [⟨(8416598/10000000),(17972848/10000000),(22497131/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (23099/10000) (56543/25000) .defect [⟨(8522766/10000000),(17367852/10000000),(22527240/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (23099/10000) (56543/25000) .defect [⟨(8603480/10000000),(16756477/10000000),(22496363/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (23099/10000) (56543/25000) .defect [⟨(8657857/10000000),(16140265/10000000),(22407500/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (23099/10000) (56543/25000) .defect [⟨(8662189/10000000),(15514374/10000000),(22244741/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (23099/10000) (56543/25000) .defect [⟨(8769123/10000000),(15102373/10000000),(22319728/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (23099/10000) (56543/25000) .defect [⟨(8854886/10000000),(14739153/10000000),(22503110/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (23099/10000) (56543/25000) .defect [⟨(8916790/10000000),(14354738/10000000),(22631430/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (23099/10000) (56543/25000) .defect [⟨(8952119/10000000),(13949077/10000000),(22702713/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (23099/10000) (56543/25000) .defect [⟨(8734833/10000000),(13498561/10000000),(22261234/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[14]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[14]'(by decide)).beta (Fifteen.Seed.band10.val.signs[14]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band10.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band334
