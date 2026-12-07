module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band209
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨19361/16000,119527/96000⟩, ⟨482095951/20000000000,482095951/10000000000⟩, (RationalRange.mk (-1175864713/6000000000) (5071700503/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (6014/3125) (211719/100000) .defect [⟨(5007880/10000000),(17358276/10000000),(14656593/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (6014/3125) (211719/100000) .defect [⟨(5018327/10000000),(17224359/10000000),(14960057/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (6014/3125) (211719/100000) .defect [⟨(4956554/10000000),(16855955/10000000),(15220152/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (6014/3125) (211719/100000) .defect [⟨(4891926/10000000),(16481184/10000000),(15447426/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (6014/3125) (211719/100000) .defect [⟨(4825488/10000000),(16101452/10000000),(15642858/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (6014/3125) (211719/100000) .defect [⟨(4756191/10000000),(15723610/10000000),(15802528/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (6014/3125) (211719/100000) .defect [⟨(4888334/10000000),(15553941/10000000),(16160482/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (6014/3125) (211719/100000) .defect [⟨(4997034/10000000),(15367078/10000000),(16492644/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (6014/3125) (211719/100000) .defect [⟨(5099798/10000000),(15164007/10000000),(16796839/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (6014/3125) (211719/100000) .defect [⟨(5195822/10000000),(14945264/10000000),(17072423/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (6014/3125) (211719/100000) .defect [⟨(5284393/10000000),(14711433/10000000),(17318861/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (6014/3125) (211719/100000) .defect [⟨(5364883/10000000),(14463152/10000000),(17535713/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (6014/3125) (211719/100000) .geometry [⟨(5436758/10000000),(14201114/10000000),(17722626/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (6014/3125) (211719/100000) .geometry [⟨(5439680/10000000),(13900353/10000000),(17731890/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[17]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[17]'(by decide)).beta (Fifteen.Seed.band06.val.signs[17]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band06.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band209
