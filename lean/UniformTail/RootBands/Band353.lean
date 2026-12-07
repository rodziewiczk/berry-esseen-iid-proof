module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band353
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨132971/96000,11361/8000⟩, ⟨-14663758917/32000000000,-34215437473/80000000000⟩, (RationalRange.mk (-10899132153/10000000000) (-2087072539/2500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (288803/100000) (144271/100000) .defect [⟨(21949424/10000000),(18727603/10000000),(46570315/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (288803/100000) (144271/100000) .defect [⟨(21791837/10000000),(18525734/10000000),(46102477/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (288803/100000) (144271/100000) .defect [⟨(21657249/10000000),(18301496/10000000),(45650291/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (288803/100000) (144271/100000) .defect [⟨(21518201/10000000),(18077323/10000000),(45196036/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (288803/100000) (144271/100000) .defect [⟨(21372961/10000000),(17851773/10000000),(44738605/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (288803/100000) (144271/100000) .defect [⟨(21225402/10000000),(17627959/10000000),(44280493/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (288803/100000) (144271/100000) .defect [⟨(21047984/10000000),(17383623/10000000),(43804037/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (288803/100000) (144271/100000) .defect [⟨(20892663/10000000),(17160690/10000000),(43342562/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (288803/100000) (144271/100000) .defect [⟨(20732105/10000000),(16937002/10000000),(42878526/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (288803/100000) (144271/100000) .defect [⟨(20544689/10000000),(16695309/10000000),(42398071/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (288803/100000) (144271/100000) .defect [⟨(20378701/10000000),(16474092/10000000),(41932126/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (288803/100000) (144271/100000) .defect [⟨(20196120/10000000),(16253503/10000000),(41442348/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (288803/100000) (144271/100000) .defect [⟨(19737667/10000000),(16014859/10000000),(40510310/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (288803/100000) (144271/100000) .defect [⟨(19293561/10000000),(15795141/10000000),(39573277/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[1]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[1]'(by decide)).beta (Fifteen.Seed.band11.val.signs[1]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band11.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band353
