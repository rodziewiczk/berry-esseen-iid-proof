module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band172
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨22561/19200,19361/16000⟩, ⟨-1797177761/20000000000,-5391533283/80000000000⟩, (RationalRange.mk (-3783409327/10000000000) (170339857/2500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (103451/50000) (182813/100000) .defect [⟨(5400928/10000000),(16810613/10000000),(19024502/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (103451/50000) (182813/100000) .defect [⟨(5454926/10000000),(16521146/10000000),(19116051/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (103451/50000) (182813/100000) .defect [⟨(5502522/10000000),(16138129/10000000),(19179631/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (103451/50000) (182813/100000) .defect [⟨(5543280/10000000),(15752657/10000000),(19215951/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (103451/50000) (182813/100000) .defect [⟨(5576840/10000000),(15365146/10000000),(19225748/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (103451/50000) (182813/100000) .defect [⟨(5602914/10000000),(14976012/10000000),(19209780/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (103451/50000) (182813/100000) .defect [⟨(5621282/10000000),(14585671/10000000),(19168816/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (103451/50000) (182813/100000) .defect [⟨(5600170/10000000),(14153450/10000000),(19067563/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (103451/50000) (182813/100000) .defect [⟨(5602714/10000000),(13762117/10000000),(18979198/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (103451/50000) (182813/100000) .defect [⟨(5579119/10000000),(13362985/10000000),(18847677/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (103451/50000) (182813/100000) .defect [⟨(5565664/10000000),(12986688/10000000),(18714814/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (103451/50000) (182813/100000) .defect [⟨(5526304/10000000),(12589406/10000000),(18540678/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (103451/50000) (182813/100000) .defect [⟨(5497733/10000000),(12233193/10000000),(18391922/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (103451/50000) (182813/100000) .defect [⟨(5437444/10000000),(11991277/10000000),(18199363/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[12]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[12]'(by decide)).beta (Fifteen.Seed.band05.val.signs[12]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band05.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band172
