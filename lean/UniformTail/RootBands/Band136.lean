module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band136
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨27361/24000,22561/19200⟩, ⟨-103220317/625000000,-722542219/5000000000⟩, (RationalRange.mk (-14051331721/30000000000) (-4462278497/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (211719/100000) (81771/50000) .defect [⟨(6544713/10000000),(16214972/10000000),(22362383/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (211719/100000) (81771/50000) .defect [⟨(6569757/10000000),(15979876/10000000),(22334087/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (211719/100000) (81771/50000) .defect [⟨(6561520/10000000),(15646709/10000000),(22257692/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (211719/100000) (81771/50000) .defect [⟨(6576816/10000000),(15350713/10000000),(22198815/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (211719/100000) (81771/50000) .defect [⟨(6587154/10000000),(15054604/10000000),(22125149/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (211719/100000) (81771/50000) .defect [⟨(6575156/10000000),(14735796/10000000),(22017645/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (211719/100000) (81771/50000) .defect [⟨(6575501/10000000),(14440027/10000000),(21915750/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (211719/100000) (81771/50000) .defect [⟨(6553658/10000000),(14122134/10000000),(21781178/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (211719/100000) (81771/50000) .defect [⟨(6517201/10000000),(13803432/10000000),(21622896/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (211719/100000) (81771/50000) .defect [⟨(6502643/10000000),(13521010/10000000),(21481705/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (211719/100000) (81771/50000) .defect [⟨(6466317/10000000),(13217972/10000000),(21309508/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (211719/100000) (81771/50000) .defect [⟨(6416641/10000000),(12905002/10000000),(21115987/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (211719/100000) (81771/50000) .defect [⟨(6387662/10000000),(12625134/10000000),(20938871/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (211719/100000) (81771/50000) .defect [⟨(6249358/10000000),(12325540/10000000),(20456106/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band04.val.rho (Fifteen.Seed.band04.val.signs[8]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band04.val.rho (Fifteen.Seed.band04.val.signs[8]'(by decide)).beta (Fifteen.Seed.band04.val.signs[8]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band04.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band136
