module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band264
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨15361/12000,42083/32000⟩, ⟨-4316144809/20000000000,-30213013663/160000000000⟩, (RationalRange.mk (-1370589753/2000000000) (-620591439/5000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (77/32) (86589/50000) .defect [⟨(10912883/10000000),(19490771/10000000),(29508680/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (77/32) (86589/50000) .defect [⟨(10938101/10000000),(18998893/10000000),(29312849/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (77/32) (86589/50000) .defect [⟨(10968667/10000000),(18525907/10000000),(29101120/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (77/32) (86589/50000) .defect [⟨(10956323/10000000),(18025270/10000000),(28833761/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (77/32) (86589/50000) .defect [⟨(10927442/10000000),(17524882/10000000),(28535169/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (77/32) (86589/50000) .defect [⟨(10880993/10000000),(17024058/10000000),(28205899/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (77/32) (86589/50000) .defect [⟨(10816187/10000000),(16522273/10000000),(27846597/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (77/32) (86589/50000) .defect [⟨(10712282/10000000),(16007531/10000000),(27441260/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (77/32) (86589/50000) .defect [⟨(10615898/10000000),(15527063/10000000),(27029584/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (77/32) (86589/50000) .defect [⟨(10481077/10000000),(15025692/10000000),(26574437/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (77/32) (86589/50000) .defect [⟨(10354442/10000000),(14549080/10000000),(26115051/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (77/32) (86589/50000) .defect [⟨(10191455/10000000),(14053541/10000000),(25615429/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (77/32) (86589/50000) .defect [⟨(10015793/10000000),(13562093/10000000),(25095632/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (77/32) (86589/50000) .defect [⟨(9574003/10000000),(13075356/10000000),(23968267/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[8]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[8]'(by decide)).beta (Fifteen.Seed.band08.val.signs[8]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band08.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band264
