module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band114
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨35361/32000,27361/24000⟩, ⟨743530031/20000000000,2230590093/40000000000⟩, (RationalRange.mk (-953436259/15000000000) (3706079179/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (86589/50000) (6014/3125) .defect [⟨(3747904/10000000),(15480165/10000000),(11832674/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (86589/50000) (6014/3125) .defect [⟨(3731713/10000000),(15368124/10000000),(11967661/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (86589/50000) (6014/3125) .defect [⟨(3679137/10000000),(15106776/10000000),(12091272/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (86589/50000) (6014/3125) .defect [⟨(3671893/10000000),(14926910/10000000),(12279597/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (86589/50000) (6014/3125) .defect [⟨(3657631/10000000),(14819698/10000000),(12513825/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (86589/50000) (6014/3125) .defect [⟨(3641881/10000000),(14705309/10000000),(12746147/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (86589/50000) (6014/3125) .defect [⟨(3641187/10000000),(14607279/10000000),(12992764/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (86589/50000) (6014/3125) .defect [⟨(3622781/10000000),(14479003/10000000),(13203847/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (86589/50000) (6014/3125) .defect [⟨(3603219/10000000),(14343976/10000000),(13403972/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (86589/50000) (6014/3125) .defect [⟨(3582622/10000000),(14202354/10000000),(13592882/10000000)⟩,⟨(2317448/10000000),(7388966/10000000),(8039390/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (86589/50000) (6014/3125) .defect [⟨(3561118/10000000),(14054306/10000000),(13770344/10000000)⟩,⟨(2335388/10000000),(7267814/10000000),(8050878/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (86589/50000) (6014/3125) .defect [⟨(3543206/10000000),(13900006/10000000),(13936153/10000000)⟩,⟨(2352221/10000000),(7146374/10000000),(8056393/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (86589/50000) (6014/3125) .defect [⟨(3585319/10000000),(13739642/10000000),(14090129/10000000)⟩,⟨(2369497/10000000),(7032657/10000000),(8069306/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (86589/50000) (6014/3125) .geometry [⟨(3605522/10000000),(13573411/10000000),(14139648/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band03.val.rho (Fifteen.Seed.band03.val.signs[18]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band03.val.rho (Fifteen.Seed.band03.val.signs[18]'(by decide)).beta (Fifteen.Seed.band03.val.signs[18]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band03.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band114
