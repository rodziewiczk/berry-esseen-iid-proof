module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band230
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨119527/96000,15361/12000⟩, ⟨-4096024031/16000000000,-36864216279/160000000000⟩, (RationalRange.mk (-10612019297/15000000000) (-826981103/3000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (77/32) (39681/25000) .defect [⟨(11236969/10000000),(18519209/10000000),(30896085/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (77/32) (39681/25000) .defect [⟨(11223821/10000000),(18134320/10000000),(30647321/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (77/32) (39681/25000) .defect [⟨(11198739/10000000),(17729257/10000000),(30376580/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (77/32) (39681/25000) .defect [⟨(11160969/10000000),(17323176/10000000),(30084041/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (77/32) (39681/25000) .defect [⟨(11112542/10000000),(16918385/10000000),(29772236/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (77/32) (39681/25000) .defect [⟨(11051972/10000000),(16513376/10000000),(29440573/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (77/32) (39681/25000) .defect [⟨(10981170/10000000),(16112141/10000000),(29091328/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (77/32) (39681/25000) .defect [⟨(10899636/10000000),(15725090/10000000),(28724641/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (77/32) (39681/25000) .defect [⟨(10806993/10000000),(15338452/10000000),(28340711/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (77/32) (39681/25000) .defect [⟨(10683685/10000000),(14932386/10000000),(27923409/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (77/32) (39681/25000) .defect [⟨(10572346/10000000),(14550015/10000000),(27509365/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (77/32) (39681/25000) .defect [⟨(10423476/10000000),(14141197/10000000),(27056923/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (77/32) (39681/25000) .defect [⟨(10267769/10000000),(13765280/10000000),(26550120/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (77/32) (39681/25000) .defect [⟨(9877478/10000000),(13360595/10000000),(25535690/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[6]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[6]'(by decide)).beta (Fifteen.Seed.band07.val.signs[6]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band07.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band230
