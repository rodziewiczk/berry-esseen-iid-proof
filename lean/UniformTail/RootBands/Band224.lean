module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band224
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨119527/96000,15361/12000⟩, ⟨-4096024031/10000000000,-12288072093/32000000000⟩, (RationalRange.mk (-841866371/937500000) (-23832814481/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (32487/12500) (5/4) .defect [⟨(15419461/10000000),(16205871/10000000),(39167875/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (32487/12500) (5/4) .defect [⟨(15369301/10000000),(16160391/10000000),(38997536/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (32487/12500) (5/4) .defect [⟨(15338784/10000000),(16133140/10000000),(38842486/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (32487/12500) (5/4) .defect [⟨(15286954/10000000),(16028527/10000000),(38670185/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (32487/12500) (5/4) .defect [⟨(15254619/10000000),(15941538/10000000),(38513048/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (32487/12500) (5/4) .defect [⟨(15193020/10000000),(15827162/10000000),(38332389/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (32487/12500) (5/4) .defect [⟨(15158913/10000000),(15740333/10000000),(38173237/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (32487/12500) (5/4) .defect [⟨(15105480/10000000),(15635776/10000000),(37998471/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (32487/12500) (5/4) .defect [⟨(15069647/10000000),(15549106/10000000),(37837363/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (32487/12500) (5/4) .defect [⟨(15001353/10000000),(15432144/10000000),(37650265/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (32487/12500) (5/4) .defect [⟨(14952630/10000000),(15345686/10000000),(37463326/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (32487/12500) (5/4) .defect [⟨(14822547/10000000),(15241953/10000000),(37127291/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (32487/12500) (5/4) .defect [⟨(14709564/10000000),(15155698/10000000),(36803317/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (32487/12500) (5/4) .defect [⟨(14577488/10000000),(15052398/10000000),(36462428/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[0]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[0]'(by decide)).beta (Fifteen.Seed.band07.val.signs[0]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band07.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band224
