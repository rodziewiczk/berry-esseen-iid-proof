module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band042
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨99361/96000,51361/48000⟩, ⟨-3197210961/40000000000,-1065736987/16000000000⟩, (RationalRange.mk (-331163003/1500000000) (-2104954019/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (182813/100000) (39681/25000) .defect [⟨(3184429/10000000),(13254344/10000000),(14455103/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (182813/100000) (39681/25000) .defect [⟨(3191831/10000000),(13178081/10000000),(14481495/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (182813/100000) (39681/25000) .defect [⟨(3198590/10000000),(13025106/10000000),(14503789/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (182813/100000) (39681/25000) .defect [⟨(3185654/10000000),(12839114/10000000),(14490711/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (182813/100000) (39681/25000) .defect [⟨(3191061/10000000),(12685857/10000000),(14505005/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (182813/100000) (39681/25000) .defect [⟨(3195762/10000000),(12532525/10000000),(14515282/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (182813/100000) (39681/25000) .defect [⟨(3199740/10000000),(12379146/10000000),(14521575/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (182813/100000) (39681/25000) .defect [⟨(3202978/10000000),(12225748/10000000),(14523918/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (182813/100000) (39681/25000) .defect [⟨(3205462/10000000),(12072360/10000000),(14522345/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (182813/100000) (39681/25000) .defect [⟨(3207179/10000000),(11919011/10000000),(14516892/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (182813/100000) (39681/25000) .defect [⟨(3208116/10000000),(11767575/10000000),(14507595/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (182813/100000) (39681/25000) .defect [⟨(3193486/10000000),(11596423/10000000),(14470727/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (182813/100000) (39681/25000) .defect [⟨(3192836/10000000),(11450076/10000000),(14453915/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (182813/100000) (39681/25000) .defect [⟨(3171098/10000000),(11303815/10000000),(14332671/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band01.val.rho (Fifteen.Seed.band01.val.signs[10]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band01.val.rho (Fifteen.Seed.band01.val.signs[10]'(by decide)).beta (Fifteen.Seed.band01.val.signs[10]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band01.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band042
