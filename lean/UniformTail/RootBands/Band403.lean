module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band403
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨11361/8000,139693/96000⟩, ⟨15164988753/160000000000,5054996251/40000000000⟩, (RationalRange.mk (-1883771159/7500000000) (4114476439/6000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (44271/20000) (67383/25000) .defect [⟨(9746053/10000000),(21937963/10000000),(17999809/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (44271/20000) (67383/25000) .defect [⟨(9893866/10000000),(21910979/10000000),(18643361/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (44271/20000) (67383/25000) .defect [⟨(9855599/10000000),(21440160/10000000),(19216282/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (44271/20000) (67383/25000) .defect [⟨(9781174/10000000),(20937692/10000000),(19696117/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (44271/20000) (67383/25000) .defect [⟨(9768575/10000000),(20566247/10000000),(20239333/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (44271/20000) (67383/25000) .defect [⟨(9937585/10000000),(20435190/10000000),(20999808/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (44271/20000) (67383/25000) .defect [⟨(10304302/10000000),(20269190/10000000),(21708586/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (44271/20000) (67383/25000) .defect [⟨(10628677/10000000),(20044368/10000000),(22338991/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (44271/20000) (67383/25000) .defect [⟨(10929831/10000000),(19779724/10000000),(22906501/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (44271/20000) (67383/25000) .defect [⟨(11208341/10000000),(19479878/10000000),(23412425/10000000)⟩,⟨(7393162/10000000),(10951748/10000000),(14453802/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (44271/20000) (67383/25000) .defect [⟨(11465733/10000000),(19149997/10000000),(23858594/10000000)⟩,⟨(7418149/10000000),(10657957/10000000),(14371506/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (44271/20000) (67383/25000) .defect [⟨(11659874/10000000),(18761168/10000000),(24216429/10000000)⟩,⟨(7406151/10000000),(10347162/10000000),(14205107/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (44271/20000) (67383/25000) .defect [⟨(11852232/10000000),(18364620/10000000),(24529485/10000000)⟩,⟨(7371748/10000000),(10028142/10000000),(13987609/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (44271/20000) (67383/25000) .defect [⟨(11981840/10000000),(17916171/10000000),(24756191/10000000)⟩,⟨(7255117/10000000),(9696590/10000000),(13560972/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[19]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[19]'(by decide)).beta (Fifteen.Seed.band12.val.signs[19]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band12.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band403
