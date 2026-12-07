module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band355
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨132971/96000,11361/8000⟩, ⟨-63542955307/160000000000,-14663758917/40000000000⟩, (RationalRange.mk (-2048240399/2000000000) (-2936010683/5000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (56797/20000) (153907/100000) .defect [⟨(20225474/10000000),(20262220/10000000),(43688484/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (56797/20000) (153907/100000) .defect [⟨(20090133/10000000),(19865927/10000000),(43090032/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (56797/20000) (153907/100000) .defect [⟨(19911495/10000000),(19444022/10000000),(42462119/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (56797/20000) (153907/100000) .defect [⟨(19720394/10000000),(19023307/10000000),(41825309/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (56797/20000) (153907/100000) .defect [⟨(19545377/10000000),(18635975/10000000),(41198394/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (56797/20000) (153907/100000) .defect [⟨(19330244/10000000),(18232121/10000000),(40544869/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (56797/20000) (153907/100000) .defect [⟨(19104249/10000000),(17829804/10000000),(39883966/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (56797/20000) (153907/100000) .defect [⟨(18867952/10000000),(17429302/10000000),(39216149/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (56797/20000) (153907/100000) .defect [⟨(18621927/10000000),(17030887/10000000),(38541867/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (56797/20000) (153907/100000) .defect [⟨(18368237/10000000),(16636013/10000000),(37862516/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (56797/20000) (153907/100000) .defect [⟨(18104369/10000000),(16242441/10000000),(37176502/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (56797/20000) (153907/100000) .defect [⟨(17809558/10000000),(15833464/10000000),(36470342/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (56797/20000) (153907/100000) .defect [⟨(17258078/10000000),(15446349/10000000),(35294181/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (56797/20000) (153907/100000) .defect [⟨(16547676/10000000),(15045235/10000000),(33845172/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[3]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[3]'(by decide)).beta (Fifteen.Seed.band11.val.signs[3]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band11.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band355
