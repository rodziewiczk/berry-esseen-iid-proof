module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band145
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨27361/24000,22561/19200⟩, ⟨103220317/5000000000,103220317/2500000000⟩, (RationalRange.mk (-1996735961/15000000000) (7654176031/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (182813/100000) (98633/50000) .defect [⟨(3982390/10000000),(15914926/10000000),(12968812/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (182813/100000) (98633/50000) .defect [⟨(3988101/10000000),(15804767/10000000),(13188554/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (182813/100000) (98633/50000) .defect [⟨(3923881/10000000),(15486468/10000000),(13349310/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (182813/100000) (98633/50000) .defect [⟨(3875596/10000000),(15188280/10000000),(13516256/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (182813/100000) (98633/50000) .defect [⟨(3809509/10000000),(14865322/10000000),(13639320/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (182813/100000) (98633/50000) .defect [⟨(3772293/10000000),(14609618/10000000),(13806997/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (182813/100000) (98633/50000) .defect [⟨(3769275/10000000),(14489382/10000000),(14099557/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (182813/100000) (98633/50000) .defect [⟨(3747079/10000000),(14335455/10000000),(14351397/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (182813/100000) (98633/50000) .defect [⟨(3808210/10000000),(14171940/10000000),(14586581/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (182813/100000) (98633/50000) .defect [⟨(3871323/10000000),(13999115/10000000),(14804749/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (182813/100000) (98633/50000) .defect [⟨(3931100/10000000),(13817279/10000000),(15005589/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (182813/100000) (98633/50000) .defect [⟨(3987244/10000000),(13626752/10000000),(15188835/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (182813/100000) (98633/50000) .geometry [⟨(4039489/10000000),(13427873/10000000),(15354260/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (182813/100000) (98633/50000) .geometry [⟨(4059285/10000000),(13221005/10000000),(15388626/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band04.val.rho (Fifteen.Seed.band04.val.signs[17]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band04.val.rho (Fifteen.Seed.band04.val.signs[17]'(by decide)).beta (Fifteen.Seed.band04.val.signs[17]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band04.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band145
