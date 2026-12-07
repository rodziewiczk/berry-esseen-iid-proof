module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band146
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨27361/24000,22561/19200⟩, ⟨103220317/2500000000,309660951/5000000000⟩, (RationalRange.mk (-1347686177/15000000000) (1100206463/3750000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (35599/20000) (50521/25000) .defect [⟨(4255053/10000000),(16263808/10000000),(12615733/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (35599/20000) (50521/25000) .defect [⟨(4256612/10000000),(16163246/10000000),(12818102/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (35599/20000) (50521/25000) .defect [⟨(4220332/10000000),(15893522/10000000),(13017794/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (35599/20000) (50521/25000) .defect [⟨(4165660/10000000),(15602750/10000000),(13181255/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (35599/20000) (50521/25000) .defect [⟨(4163801/10000000),(15468950/10000000),(13476432/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (35599/20000) (50521/25000) .defect [⟨(4145398/10000000),(15341331/10000000),(13765862/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (35599/20000) (50521/25000) .defect [⟨(4142120/10000000),(15226421/10000000),(14064409/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (35599/20000) (50521/25000) .defect [⟨(4119462/10000000),(15078913/10000000),(14324099/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (35599/20000) (50521/25000) .defect [⟨(4094965/10000000),(14921773/10000000),(14568335/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (35599/20000) (50521/25000) .defect [⟨(4069414/10000000),(14755249/10000000),(14796716/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (35599/20000) (50521/25000) .defect [⟨(4130579/10000000),(14579607/10000000),(15008891/10000000)⟩,⟨(2710380/10000000),(7589408/10000000),(8665213/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (35599/20000) (50521/25000) .defect [⟨(4188600/10000000),(14395130/10000000),(15204551/10000000)⟩,⟨(2730833/10000000),(7452528/10000000),(8672127/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (35599/20000) (50521/25000) .defect [⟨(4243189/10000000),(14202120/10000000),(15383431/10000000)⟩,⟨(2749255/10000000),(7313564/10000000),(8668639/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (35599/20000) (50521/25000) .geometry [⟨(4270194/10000000),(14000902/10000000),(15448011/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band04.val.rho (Fifteen.Seed.band04.val.signs[18]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band04.val.rho (Fifteen.Seed.band04.val.signs[18]'(by decide)).beta (Fifteen.Seed.band04.val.signs[18]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band04.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band146
