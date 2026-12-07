module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band143
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨27361/24000,22561/19200⟩, ⟨-103220317/5000000000,0⟩, (RationalRange.mk (-6471287581/30000000000) (3361/19200)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (6014/3125) (187631/100000) .defect [⟨(3690641/10000000),(15445688/10000000),(14171011/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (6014/3125) (187631/100000) .defect [⟨(3665038/10000000),(15275713/10000000),(14324969/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (6014/3125) (187631/100000) .defect [⟨(3600491/10000000),(14936982/10000000),(14457784/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (6014/3125) (187631/100000) .defect [⟨(3552407/10000000),(14620842/10000000),(14594943/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (6014/3125) (187631/100000) .defect [⟨(3567558/10000000),(14277027/10000000),(14685679/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (6014/3125) (187631/100000) .defect [⟨(3593000/10000000),(13931004/10000000),(14754574/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (6014/3125) (187631/100000) .defect [⟨(3613909/10000000),(13583040/10000000),(14801445/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (6014/3125) (187631/100000) .defect [⟨(3630482/10000000),(13236091/10000000),(14828509/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (6014/3125) (187631/100000) .defect [⟨(3675102/10000000),(12968381/10000000),(14917112/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (6014/3125) (187631/100000) .defect [⟨(3733574/10000000),(12788035/10000000),(15105340/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (6014/3125) (187631/100000) .defect [⟨(3770509/10000000),(12573325/10000000),(15251086/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (6014/3125) (187631/100000) .defect [⟨(3820357/10000000),(12383079/10000000),(15401844/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (6014/3125) (187631/100000) .defect [⟨(3865567/10000000),(12187037/10000000),(15533542/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (6014/3125) (187631/100000) .defect [⟨(3850356/10000000),(11958976/10000000),(15475088/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band04.val.rho (Fifteen.Seed.band04.val.signs[15]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band04.val.rho (Fifteen.Seed.band04.val.signs[15]'(by decide)).beta (Fifteen.Seed.band04.val.signs[15]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band04.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band143
