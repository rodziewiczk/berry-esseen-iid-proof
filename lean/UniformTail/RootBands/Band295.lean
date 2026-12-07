module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band295
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨42083/32000,12961/9600⟩, ⟨-20340372141/80000000000,-2260041349/10000000000⟩, (RationalRange.mk (-2906515879/3750000000) (-1157431619/6000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (250261/100000) (86589/50000) .defect [⟨(13053341/10000000),(20136648/10000000),(32915077/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (250261/100000) (86589/50000) .defect [⟨(13060947/10000000),(19628921/10000000),(32612497/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (250261/100000) (86589/50000) .defect [⟨(13045542/10000000),(19116771/10000000),(32274087/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (250261/100000) (86589/50000) .defect [⟨(13011154/10000000),(18604604/10000000),(31904735/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (250261/100000) (86589/50000) .defect [⟨(12954663/10000000),(18089725/10000000),(31503509/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (250261/100000) (86589/50000) .defect [⟨(12879896/10000000),(17576081/10000000),(31074739/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (250261/100000) (86589/50000) .defect [⟨(12760541/10000000),(17038581/10000000),(30599455/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (250261/100000) (86589/50000) .defect [⟨(12623262/10000000),(16519781/10000000),(30099286/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (250261/100000) (86589/50000) .defect [⟨(12493000/10000000),(16027095/10000000),(29594096/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (250261/100000) (86589/50000) .defect [⟨(12321673/10000000),(15514141/10000000),(29048010/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (250261/100000) (86589/50000) .defect [⟨(12134877/10000000),(15004357/10000000),(28481217/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (250261/100000) (86589/50000) .defect [⟨(11934470/10000000),(14499235/10000000),(27895691/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (250261/100000) (86589/50000) .defect [⟨(11685402/10000000),(13997669/10000000),(27220250/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (250261/100000) (86589/50000) .defect [⟨(11121657/10000000),(13482006/10000000),(25909336/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[7]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[7]'(by decide)).beta (Fifteen.Seed.band09.val.signs[7]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band09.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band295
