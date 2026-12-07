module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band336
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨12961/9600,132971/96000⟩, ⟨0,2355043333/80000000000⟩, (RationalRange.mk (-36971/96000) (13281469177/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (44271/20000) (7369/3125) .defect [⟨(6938262/10000000),(19742195/10000000),(18804261/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (44271/20000) (7369/3125) .defect [⟨(6935717/10000000),(19473933/10000000),(19247199/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (44271/20000) (7369/3125) .defect [⟨(7033315/10000000),(18981519/10000000),(19641356/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (44271/20000) (7369/3125) .defect [⟨(7221888/10000000),(18453240/10000000),(19943055/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (44271/20000) (7369/3125) .defect [⟨(7391862/10000000),(17911244/10000000),(20175015/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (44271/20000) (7369/3125) .defect [⟨(7545065/10000000),(17361471/10000000),(20343656/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (44271/20000) (7369/3125) .defect [⟨(7649077/10000000),(16784178/10000000),(20424818/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (44271/20000) (7369/3125) .defect [⟨(7825888/10000000),(16395717/10000000),(20686772/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (44271/20000) (7369/3125) .defect [⟨(8011016/10000000),(16108408/10000000),(21079063/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (44271/20000) (7369/3125) .defect [⟨(8174406/10000000),(15791691/10000000),(21414691/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (44271/20000) (7369/3125) .defect [⟨(8314337/10000000),(15447872/10000000),(21692864/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (44271/20000) (7369/3125) .defect [⟨(8401390/10000000),(15062453/10000000),(21889534/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (44271/20000) (7369/3125) .defect [⟨(8490617/10000000),(14680263/10000000),(22051392/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (44271/20000) (7369/3125) .geometry [⟨(8455645/10000000),(14251520/10000000),(21972914/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[16]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[16]'(by decide)).beta (Fifteen.Seed.band10.val.signs[16]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band10.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band336
