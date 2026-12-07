module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band451
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨-3484854711/8000000000,-804197241/2000000000⟩, (RationalRange.mk (-732048249/625000000) (-6219476723/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (37907/12500) (4209/2500) .defect [⟨(26086985/10000000),(22060764/10000000),(49384887/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (37907/12500) (4209/2500) .defect [⟨(25830681/10000000),(21560929/10000000),(48527113/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (37907/12500) (4209/2500) .defect [⟨(25555011/10000000),(21060354/10000000),(47662838/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (37907/12500) (4209/2500) .defect [⟨(25230655/10000000),(20536806/10000000),(46775576/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (37907/12500) (4209/2500) .defect [⟨(24919400/10000000),(20045934/10000000),(45900132/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (37907/12500) (4209/2500) .defect [⟨(24591554/10000000),(19563088/10000000),(45019686/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (37907/12500) (4209/2500) .defect [⟨(24219581/10000000),(19060674/10000000),(44118747/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (37907/12500) (4209/2500) .defect [⟨(23834458/10000000),(18560916/10000000),(43214574/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (37907/12500) (4209/2500) .defect [⟨(23464292/10000000),(18083470/10000000),(42322751/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (37907/12500) (4209/2500) .defect [⟨(23054533/10000000),(17589423/10000000),(41412587/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (37907/12500) (4209/2500) .defect [⟨(22634335/10000000),(17099252/10000000),(40500219/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (37907/12500) (4209/2500) .defect [⟨(22204765/10000000),(16613434/10000000),(39586053/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (37907/12500) (4209/2500) .defect [⟨(21271019/10000000),(16130994/10000000),(37922024/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (37907/12500) (4209/2500) .defect [⟨(20187909/10000000),(15638653/10000000),(36018720/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[3]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[3]'(by decide)).beta (Fifteen.Seed.band14.val.signs[3]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band451
