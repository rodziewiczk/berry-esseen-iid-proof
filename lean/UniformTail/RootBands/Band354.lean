module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band354
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨132971/96000,11361/8000⟩, ⟨-34215437473/80000000000,-63542955307/160000000000⟩, (RationalRange.mk (-10577767131/10000000000) (-7068114979/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (56797/20000) (144271/100000) .defect [⟨(21111455/10000000),(19522182/10000000),(45168139/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (56797/20000) (144271/100000) .defect [⟨(20937310/10000000),(19199680/10000000),(44594282/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (56797/20000) (144271/100000) .defect [⟨(20782838/10000000),(18890733/10000000),(44033335/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (56797/20000) (144271/100000) .defect [⟨(20591611/10000000),(18563476/10000000),(43448700/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (56797/20000) (144271/100000) .defect [⟨(20417760/10000000),(18257631/10000000),(42875567/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (56797/20000) (144271/100000) .defect [⟨(20212870/10000000),(17933315/10000000),(42282638/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (56797/20000) (144271/100000) .defect [⟨(20023351/10000000),(17628342/10000000),(41699972/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (56797/20000) (144271/100000) .defect [⟨(19802190/10000000),(17304373/10000000),(41097235/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (56797/20000) (144271/100000) .defect [⟨(19576115/10000000),(16983040/10000000),(40491712/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (56797/20000) (144271/100000) .defect [⟨(19342359/10000000),(16661980/10000000),(39881627/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (56797/20000) (144271/100000) .defect [⟨(19102936/10000000),(16342673/10000000),(39268278/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (56797/20000) (144271/100000) .defect [⟨(18858205/10000000),(16025261/10000000),(38651893/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (56797/20000) (144271/100000) .defect [⟨(18309075/10000000),(15709881/10000000),(37510627/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (56797/20000) (144271/100000) .defect [⟨(17701254/10000000),(15397389/10000000),(36252833/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[2]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[2]'(by decide)).beta (Fifteen.Seed.band11.val.signs[2]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band11.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band354
