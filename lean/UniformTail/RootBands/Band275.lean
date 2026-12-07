module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band275
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨15361/12000,42083/32000⟩, ⟨12948434427/160000000000,4316144809/40000000000⟩, (RationalRange.mk (-71422007/500000000) (5145839101/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (98633/50000) (7369/3125) .defect [⟨(6952036/10000000),(19435836/10000000),(15193841/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (98633/50000) (7369/3125) .defect [⟨(7016764/10000000),(19387957/10000000),(15604948/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (98633/50000) (7369/3125) .defect [⟨(6941417/10000000),(18980659/10000000),(15955878/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (98633/50000) (7369/3125) .defect [⟨(6915976/10000000),(18627980/10000000),(16319382/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (98633/50000) (7369/3125) .defect [⟨(6916461/10000000),(18506032/10000000),(16861725/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (98633/50000) (7369/3125) .defect [⟨(6911128/10000000),(18371901/10000000),(17383248/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (98633/50000) (7369/3125) .defect [⟨(6897161/10000000),(18213516/10000000),(17870888/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (98633/50000) (7369/3125) .defect [⟨(6930093/10000000),(18032551/10000000),(18324257/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (98633/50000) (7369/3125) .defect [⟨(7102256/10000000),(17830888/10000000),(18743276/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (98633/50000) (7369/3125) .defect [⟨(7240631/10000000),(17583898/10000000),(19102390/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (98633/50000) (7369/3125) .defect [⟨(7368539/10000000),(17316031/10000000),(19424180/10000000)⟩,⟨(4861667/10000000),(9365846/10000000),(11405834/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (98633/50000) (7369/3125) .defect [⟨(7508346/10000000),(17051109/10000000),(19729419/10000000)⟩,⟨(4879973/10000000),(9143557/10000000),(11342636/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (98633/50000) (7369/3125) .defect [⟨(7611810/10000000),(16744078/10000000),(19974104/10000000)⟩,⟨(4888034/10000000),(8912963/10000000),(11244060/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (98633/50000) (7369/3125) .defect [⟨(7682265/10000000),(16418806/10000000),(20126908/10000000)⟩,⟨(4872293/10000000),(8674363/10000000),(11058121/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[19]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[19]'(by decide)).beta (Fifteen.Seed.band08.val.signs[19]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band08.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band275
