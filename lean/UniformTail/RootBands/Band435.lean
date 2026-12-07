module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band435
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨139693/96000,71527/48000⟩, ⟨15637421589/160000000000,5212473863/40000000000⟩, (RationalRange.mk (-1675976819/6000000000) (21818503957/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (56543/25000) (279167/100000) .defect [⟨(10507502/10000000),(22494871/10000000),(18681300/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (56543/25000) (279167/100000) .defect [⟨(10677087/10000000),(22474656/10000000),(19386263/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (56543/25000) (279167/100000) .defect [⟨(10642521/10000000),(21986882/10000000),(20012232/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (56543/25000) (279167/100000) .defect [⟨(10600370/10000000),(21487006/10000000),(20561574/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (56543/25000) (279167/100000) .defect [⟨(10569786/10000000),(21041691/10000000),(21087167/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (56543/25000) (279167/100000) .defect [⟨(10934653/10000000),(20916156/10000000),(21913871/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (56543/25000) (279167/100000) .defect [⟨(11355204/10000000),(20748702/10000000),(22680612/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (56543/25000) (279167/100000) .defect [⟨(11759723/10000000),(20540437/10000000),(23384158/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (56543/25000) (279167/100000) .defect [⟨(12105718/10000000),(20265589/10000000),(23996851/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (56543/25000) (279167/100000) .defect [⟨(12430911/10000000),(19956288/10000000),(24545763/10000000)⟩,⟨(8213554/10000000),(11313943/10000000),(15378634/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (56543/25000) (279167/100000) .defect [⟨(12718552/10000000),(19604859/10000000),(25020640/10000000)⟩,⟨(8243075/10000000),(11002739/10000000),(15297239/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (56543/25000) (279167/100000) .defect [⟨(12971579/10000000),(19217713/10000000),(25424378/10000000)⟩,⟨(8225352/10000000),(10676476/10000000),(15113717/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (56543/25000) (279167/100000) .defect [⟨(13155679/10000000),(18773510/10000000),(25735652/10000000)⟩,⟨(8171438/10000000),(10333758/10000000),(14850901/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (56543/25000) (279167/100000) .defect [⟨(13299997/10000000),(18297419/10000000),(25974168/10000000)⟩,⟨(7994822/10000000),(9979959/10000000),(14312442/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[19]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[19]'(by decide)).beta (Fifteen.Seed.band13.val.signs[19]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band13.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band435
