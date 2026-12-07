module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band035
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨99361/96000,51361/48000⟩, ⟨-13854580831/80000000000,-3197210961/20000000000⟩, (RationalRange.mk (-11277150763/30000000000) (-8783455031/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4919027/10000000),(13302295/10000000),(19515399/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4906486/10000000),(13262866/10000000),(19481072/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4908385/10000000),(13211232/10000000),(19465941/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4909947/10000000),(13126008/10000000),(19449480/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4911170/10000000),(13040872/10000000),(19431699/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4912052/10000000),(12955828/10000000),(19412607/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4912594/10000000),(12870882/10000000),(19392215/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4912793/10000000),(12788630/10000000),(19370534/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4912651/10000000),(12707583/10000000),(19347573/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4894073/10000000),(12599354/10000000),(19298542/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4893244/10000000),(12518482/10000000),(19273090/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4892072/10000000),(12437698/10000000),(19246388/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4874345/10000000),(12357007/10000000),(19151132/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4849242/10000000),(12276412/10000000),(19025236/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band01.val.rho (Fifteen.Seed.band01.val.signs[3]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band01.val.rho (Fifteen.Seed.band01.val.signs[3]'(by decide)).beta (Fifteen.Seed.band01.val.signs[3]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band01.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band035
