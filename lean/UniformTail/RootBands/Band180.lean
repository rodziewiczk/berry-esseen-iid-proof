module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band180
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨22561/19200,19361/16000⟩, ⟨1797177761/20000000000,1797177761/16000000000⟩, (RationalRange.mk (-174453801/10000000000) (1042687117/2500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (86589/50000) (216537/100000) .defect [⟨(5406214/10000000),(17607688/10000000),(12692946/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (86589/50000) (216537/100000) .defect [⟨(5492512/10000000),(17715950/10000000),(13045034/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (86589/50000) (216537/100000) .defect [⟨(5501810/10000000),(17652865/10000000),(13434472/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (86589/50000) (216537/100000) .defect [⟨(5519247/10000000),(17590201/10000000),(13825419/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (86589/50000) (216537/100000) .defect [⟨(5502785/10000000),(17480892/10000000),(14173521/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (86589/50000) (216537/100000) .defect [⟨(5500525/10000000),(17378800/10000000),(14534968/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (86589/50000) (216537/100000) .defect [⟨(5494865/10000000),(17264208/10000000),(14880288/10000000)⟩,⟨(3601876/10000000),(9578945/10000000),(9379170/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (86589/50000) (216537/100000) .defect [⟨(5467743/10000000),(17116809/10000000),(15187116/10000000)⟩,⟨(3619728/10000000),(9423568/10000000),(9586785/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (86589/50000) (216537/100000) .defect [⟨(5469156/10000000),(16992769/10000000),(15513619/10000000)⟩,⟨(3673263/10000000),(9267878/10000000),(9741241/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (86589/50000) (216537/100000) .defect [⟨(5436139/10000000),(16821254/10000000),(15784877/10000000)⟩,⟨(3725317/10000000),(9104429/10000000),(9880345/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (86589/50000) (216537/100000) .defect [⟨(5419051/10000000),(16658934/10000000),(16058865/10000000)⟩,⟨(3749760/10000000),(8939623/10000000),(9874482/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (86589/50000) (216537/100000) .defect [⟨(5381282/10000000),(16464441/10000000),(16292543/10000000)⟩,⟨(3768060/10000000),(8769804/10000000),(9839201/10000000)⟩,⟨(3700710/10000000),(8517479/10000000),(9403660/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (86589/50000) (216537/100000) .geometry [⟨(5388631/10000000),(16258912/10000000),(16506857/10000000)⟩,⟨(3785522/10000000),(8606854/10000000),(9805562/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (86589/50000) (216537/100000) .geometry [⟨(5433558/10000000),(16042704/10000000),(16632690/10000000)⟩,⟨(3774078/10000000),(8446804/10000000),(9625172/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[20]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[20]'(by decide)).beta (Fifteen.Seed.band05.val.signs[20]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band05.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band180
