module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band340
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨12961/9600,132971/96000⟩, ⟨2355043333/20000000000,2355043333/16000000000⟩, (RationalRange.mk (-3809758063/30000000000) (19494641407/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (50521/25000) (32487/12500) .defect [⟨(8682004/10000000),(20811083/10000000),(15947467/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (50521/25000) (32487/12500) .defect [⟨(8806971/10000000),(20856792/10000000),(16451296/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (50521/25000) (32487/12500) .defect [⟨(8772150/10000000),(20473122/10000000),(16936433/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (50521/25000) (32487/12500) .defect [⟨(8832514/10000000),(20358477/10000000),(17623216/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (50521/25000) (32487/12500) .defect [⟨(8866851/10000000),(20281661/10000000),(18324659/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (50521/25000) (32487/12500) .defect [⟨(8862186/10000000),(20152695/10000000),(18966852/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (50521/25000) (32487/12500) .defect [⟨(8873398/10000000),(20016794/10000000),(19593224/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (50521/25000) (32487/12500) .defect [⟨(8909234/10000000),(19831265/10000000),(20157243/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (50521/25000) (32487/12500) .defect [⟨(9169299/10000000),(19637040/10000000),(20697197/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (50521/25000) (32487/12500) .defect [⟨(9394325/10000000),(19396193/10000000),(21173235/10000000)⟩,⟨(6509923/10000000),(10796384/10000000),(13224731/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (50521/25000) (32487/12500) .defect [⟨(9576080/10000000),(19104614/10000000),(21580056/10000000)⟩,⟨(6575905/10000000),(10553869/10000000),(13275162/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (50521/25000) (32487/12500) .defect [⟨(9767861/10000000),(18809211/10000000),(21960365/10000000)⟩,⟨(6589314/10000000),(10304647/10000000),(13179156/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (50521/25000) (32487/12500) .defect [⟨(9944516/10000000),(18491797/10000000),(22294559/10000000)⟩,⟨(6588280/10000000),(10047030/10000000),(13044410/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (50521/25000) (32487/12500) .geometry [⟨(10071773/10000000),(18126062/10000000),(22556751/10000000)⟩,⟨(6500100/10000000),(9778522/10000000),(12652086/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[20]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[20]'(by decide)).beta (Fifteen.Seed.band10.val.signs[20]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band10.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band340
