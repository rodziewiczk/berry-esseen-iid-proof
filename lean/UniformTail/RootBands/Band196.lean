module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band196
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨19361/16000,119527/96000⟩, ⟨-1446287853/5000000000,-5303055461/20000000000⟩, (RationalRange.mk (-4304154211/6000000000) (-12448711483/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (77/32) (149089/100000) .defect [⟨(11284070/10000000),(17376222/10000000),(31745334/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (77/32) (149089/100000) .defect [⟨(11252978/10000000),(17122474/10000000),(31510590/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (77/32) (149089/100000) .defect [⟨(11236442/10000000),(16845756/10000000),(31283425/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (77/32) (149089/100000) .defect [⟨(11192256/10000000),(16545632/10000000),(31026296/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (77/32) (149089/100000) .defect [⟨(11142741/10000000),(16247052/10000000),(30759522/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (77/32) (149089/100000) .defect [⟨(11087359/10000000),(15952197/10000000),(30482877/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (77/32) (149089/100000) .defect [⟨(11018096/10000000),(15658272/10000000),(30189513/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (77/32) (149089/100000) .defect [⟨(10952976/10000000),(15375571/10000000),(29895588/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (77/32) (149089/100000) .defect [⟨(10869071/10000000),(15079839/10000000),(29581068/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (77/32) (149089/100000) .defect [⟨(10793174/10000000),(14799297/10000000),(29269747/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (77/32) (149089/100000) .defect [⟨(10712127/10000000),(14519996/10000000),(28950191/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (77/32) (149089/100000) .defect [⟨(10613977/10000000),(14229400/10000000),(28612071/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (77/32) (149089/100000) .defect [⟨(10478533/10000000),(13952985/10000000),(28168778/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (77/32) (149089/100000) .defect [⟨(10204100/10000000),(13666808/10000000),(27403072/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[4]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[4]'(by decide)).beta (Fifteen.Seed.band06.val.signs[4]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band06.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band196
