module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band212
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨19361/16000,119527/96000⟩, ⟨482095951/5000000000,482095951/4000000000⟩, (RationalRange.mk (-279830171/7500000000) (13977453713/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (35599/20000) (56543/25000) .defect [⟨(6004512/10000000),(18269640/10000000),(13339863/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (35599/20000) (56543/25000) .defect [⟨(6098861/10000000),(18314419/10000000),(13690432/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (35599/20000) (56543/25000) .defect [⟨(6110962/10000000),(18247410/10000000),(14140643/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (35599/20000) (56543/25000) .defect [⟨(6128079/10000000),(18181600/10000000),(14593365/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (35599/20000) (56543/25000) .defect [⟨(6131802/10000000),(18090893/10000000),(15033428/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (35599/20000) (56543/25000) .defect [⟨(6130532/10000000),(17984092/10000000),(15454479/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (35599/20000) (56543/25000) .defect [⟨(6125212/10000000),(17862181/10000000),(15856067/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (35599/20000) (56543/25000) .defect [⟨(6114857/10000000),(17724116/10000000),(16235716/10000000)⟩,⟨(4083477/10000000),(9805960/10000000),(10189129/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (35599/20000) (56543/25000) .defect [⟨(6079387/10000000),(17548791/10000000),(16570563/10000000)⟩,⟨(4147934/10000000),(9624633/10000000),(10354690/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (35599/20000) (56543/25000) .defect [⟨(6061903/10000000),(17381415/10000000),(16906023/10000000)⟩,⟨(4213116/10000000),(9440814/10000000),(10514789/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (35599/20000) (56543/25000) .defect [⟨(6019193/10000000),(17176492/10000000),(17194662/10000000)⟩,⟨(4239589/10000000),(9251028/10000000),(10495293/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (35599/20000) (56543/25000) .defect [⟨(6110368/10000000),(16979878/10000000),(17481572/10000000)⟩,⟨(4263101/10000000),(9080663/10000000),(10474785/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (35599/20000) (56543/25000) .geometry [⟨(6192988/10000000),(16747058/10000000),(17721535/10000000)⟩,⟨(4282116/10000000),(8905305/10000000),(10435906/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (35599/20000) (56543/25000) .geometry [⟨(6251538/10000000),(16500964/10000000),(17876535/10000000)⟩,⟨(4263945/10000000),(8723201/10000000),(10228847/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[20]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[20]'(by decide)).beta (Fifteen.Seed.band06.val.signs[20]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band06.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band212
