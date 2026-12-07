module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band341
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨12961/9600,132971/96000⟩, ⟨2355043333/16000000000,7065129999/40000000000⟩, (RationalRange.mk (-1637318119/30000000000) (20890333459/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (98633/50000) (132357/50000) .defect [⟨(9105059/10000000),(20973007/10000000),(15407995/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (98633/50000) (132357/50000) .defect [⟨(9322060/10000000),(21156342/10000000),(15948334/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (98633/50000) (132357/50000) .defect [⟨(9379771/10000000),(21137318/10000000),(16663908/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (98633/50000) (132357/50000) .defect [⟨(9424106/10000000),(21093628/10000000),(17376723/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (98633/50000) (132357/50000) .defect [⟨(9484531/10000000),(21044005/10000000),(18088578/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (98633/50000) (132357/50000) .defect [⟨(9505439/10000000),(20944168/10000000),(18744608/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (98633/50000) (132357/50000) .defect [⟨(9491916/10000000),(20798267/10000000),(19346887/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (98633/50000) (132357/50000) .defect [⟨(9493437/10000000),(20645654/10000000),(19933268/10000000)⟩,⟨(6666417/10000000),(11787600/10000000),(12802683/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (98633/50000) (132357/50000) .defect [⟨(9457028/10000000),(20444144/10000000),(20457945/10000000)⟩,⟨(6824548/10000000),(11531489/10000000),(13131942/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (98633/50000) (132357/50000) .defect [⟨(9649356/10000000),(20239649/10000000),(20964706/10000000)⟩,⟨(6978285/10000000),(11314912/10000000),(13442501/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (98633/50000) (132357/50000) .defect [⟨(9856942/10000000),(19986971/10000000),(21406451/10000000)⟩,⟨(7098717/10000000),(11089539/10000000),(13642915/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (98633/50000) (132357/50000) .defect [⟨(10053959/10000000),(19712181/10000000),(21807045/10000000)⟩,⟨(7121972/10000000),(10855421/10000000),(13571181/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (98633/50000) (132357/50000) .live [⟨(10205800/10000000),(19389816/10000000),(22140413/10000000)⟩,⟨(7129420/10000000),(10609950/10000000),(13455620/10000000)⟩,⟨(6794247/10000000),(10067981/10000000),(12274013/10000000)⟩,⟨(6766560/10000000),(10013237/10000000),(12165724/10000000)⟩,⟨(6764324/10000000),(10008598/10000000),(12156788/10000000)⟩,⟨(6764143/10000000),(10008220/10000000),(12156064/10000000)⟩,⟨(6764129/10000000),(10008189/10000000),(12156006/10000000)⟩,⟨(6764128/10000000),(10008187/10000000),(12156001/10000000)⟩] (.live ⟨⟨67231893106692648751/165065397365000000000,97833504258307351249/228875421842500000000⟩,⟨33013079473/39564328228,91550168737/79128656456⟩,⟨(6764128/10000000),(10008187/10000000),(12156001/10000000)⟩⟩))
  | ⟨13, _⟩ => (RootProjection.mk (98633/50000) (132357/50000) .geometry [⟨(10367356/10000000),(19066362/10000000),(22449006/10000000)⟩,⟨(6987627/10000000),(10357100/10000000),(12915577/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[21]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[21]'(by decide)).beta (Fifteen.Seed.band10.val.signs[21]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band10.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band341
