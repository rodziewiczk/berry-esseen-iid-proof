module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band002
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨1,99361/96000⟩, ⟨-10621864673/80000000000,-19726320107/160000000000⟩, (RationalRange.mk (-1035788221/3750000000) (-1773519949/7500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (187631/100000) (144271/100000) .defect [⟨(3654829/10000000),(12245066/10000000),(16177389/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (187631/100000) (144271/100000) .defect [⟨(3655790/10000000),(12237988/10000000),(16176173/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (187631/100000) (144271/100000) .defect [⟨(3656689/10000000),(12230615/10000000),(16174633/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (187631/100000) (144271/100000) .defect [⟨(3657525/10000000),(12222952/10000000),(16172769/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (187631/100000) (144271/100000) .defect [⟨(3658298/10000000),(12196461/10000000),(16170582/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (187631/100000) (144271/100000) .defect [⟨(3659008/10000000),(12154029/10000000),(16168074/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (187631/100000) (144271/100000) .defect [⟨(3659655/10000000),(12111621/10000000),(16165245/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (187631/100000) (144271/100000) .defect [⟨(3660238/10000000),(12069236/10000000),(16162096/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (187631/100000) (144271/100000) .defect [⟨(3660757/10000000),(12026876/10000000),(16158628/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (187631/100000) (144271/100000) .defect [⟨(3661211/10000000),(11984540/10000000),(16154843/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (187631/100000) (144271/100000) .defect [⟨(3640936/10000000),(11915555/10000000),(16102671/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (187631/100000) (144271/100000) .defect [⟨(3632909/10000000),(11875193/10000000),(16055315/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (187631/100000) (144271/100000) .defect [⟨(3624822/10000000),(11834850/10000000),(16007650/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (187631/100000) (144271/100000) .defect [⟨(3616676/10000000),(11794527/10000000),(15959681/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[2]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[2]'(by decide)).beta (Fifteen.Seed.band00.val.signs[2]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band00.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band002
