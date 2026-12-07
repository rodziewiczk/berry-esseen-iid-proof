module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band003
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨1,99361/96000⟩, ⟨-19726320107/160000000000,-4552227717/40000000000⟩, (RationalRange.mk (-7814400857/30000000000) (-6409959529/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (187631/100000) (149089/100000) .defect [⟨(3488023/10000000),(12254332/10000000),(15673393/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (187631/100000) (149089/100000) .defect [⟨(3489375/10000000),(12246261/10000000),(15674218/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (187631/100000) (149089/100000) .defect [⟨(3490648/10000000),(12237806/10000000),(15674611/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (187631/100000) (149089/100000) .defect [⟨(3491843/10000000),(12211959/10000000),(15674574/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (187631/100000) (149089/100000) .defect [⟨(3492959/10000000),(12161698/10000000),(15674109/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (187631/100000) (149089/100000) .defect [⟨(3493994/10000000),(12111467/10000000),(15673216/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (187631/100000) (149089/100000) .defect [⟨(3494950/10000000),(12061268/10000000),(15671897/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (187631/100000) (149089/100000) .defect [⟨(3495824/10000000),(12011102/10000000),(15670154/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (187631/100000) (149089/100000) .defect [⟨(3496618/10000000),(11960970/10000000),(15667988/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (187631/100000) (149089/100000) .defect [⟨(3497330/10000000),(11910872/10000000),(15665400/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (187631/100000) (149089/100000) .defect [⟨(3497960/10000000),(11860810/10000000),(15662392/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (187631/100000) (149089/100000) .defect [⟨(3492555/10000000),(11812733/10000000),(15627806/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (187631/100000) (149089/100000) .defect [⟨(3483391/10000000),(11765020/10000000),(15573540/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (187631/100000) (149089/100000) .defect [⟨(3457758/10000000),(11689420/10000000),(15492291/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[3]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[3]'(by decide)).beta (Fifteen.Seed.band00.val.signs[3]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band00.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band003
