module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band452
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨-804197241/2000000000,-2948723217/8000000000⟩, (RationalRange.mk (-453886231/400000000) (-153046587/312500000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (149219/50000) (86589/50000) .defect [⟨(24840900/10000000),(22709064/10000000),(47542030/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (149219/50000) (86589/50000) .defect [⟨(24614918/10000000),(22133210/10000000),(46669568/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (149219/50000) (86589/50000) .defect [⟨(24361250/10000000),(21555305/10000000),(45783068/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (149219/50000) (86589/50000) .defect [⟨(24081174/10000000),(20976231/10000000),(44883632/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (149219/50000) (86589/50000) .defect [⟨(23776041/10000000),(20396860/10000000),(43972304/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (149219/50000) (86589/50000) .defect [⟨(23417568/10000000),(19805486/10000000),(43033307/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (149219/50000) (86589/50000) .defect [⟨(23038622/10000000),(19226461/10000000),(42085394/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (149219/50000) (86589/50000) .defect [⟨(22640142/10000000),(18649909/10000000),(41129111/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (149219/50000) (86589/50000) .defect [⟨(22223606/10000000),(18076572/10000000),(40165261/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (149219/50000) (86589/50000) .defect [⟨(21787325/10000000),(17504928/10000000),(39192809/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (149219/50000) (86589/50000) .defect [⟨(21339774/10000000),(16940589/10000000),(38216420/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (149219/50000) (86589/50000) .defect [⟨(20853094/10000000),(16363726/10000000),(37220158/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (149219/50000) (86589/50000) .defect [⟨(19930487/10000000),(15810179/10000000),(35542832/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (149219/50000) (86589/50000) .defect [⟨(18785182/10000000),(15248340/10000000),(33502648/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[4]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[4]'(by decide)).beta (Fifteen.Seed.band14.val.signs[4]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band452
