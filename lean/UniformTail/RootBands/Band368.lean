module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band368
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨132971/96000,11361/8000⟩, ⟨0,4887919639/160000000000⟩, (RationalRange.mk (-3361/8000) (4798518561/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (56543/25000) (245443/100000) .defect [⟨(7532479/10000000),(20329555/10000000),(19641408/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (56543/25000) (245443/100000) .defect [⟨(7559548/10000000),(20066904/10000000),(20162750/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (56543/25000) (245443/100000) .defect [⟨(7797227/10000000),(19554187/10000000),(20602305/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (56543/25000) (245443/100000) .defect [⟨(8022047/10000000),(18998623/10000000),(20935920/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (56543/25000) (245443/100000) .defect [⟨(8256849/10000000),(18456641/10000000),(21218593/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (56543/25000) (245443/100000) .defect [⟨(8411818/10000000),(17850281/10000000),(21378556/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (56543/25000) (245443/100000) .defect [⟨(8568219/10000000),(17267094/10000000),(21491435/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (56543/25000) (245443/100000) .defect [⟨(8802839/10000000),(16877816/10000000),(21790083/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (56543/25000) (245443/100000) .defect [⟨(9020176/10000000),(16576430/10000000),(22220016/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (56543/25000) (245443/100000) .defect [⟨(9211163/10000000),(16241658/10000000),(22586723/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (56543/25000) (245443/100000) .defect [⟨(9343101/10000000),(15849945/10000000),(22865370/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (56543/25000) (245443/100000) .defect [⟨(9475379/10000000),(15466551/10000000),(23103306/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (56543/25000) (245443/100000) .defect [⟨(9549092/10000000),(15031676/10000000),(23254991/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (56543/25000) (245443/100000) .geometry [⟨(9515384/10000000),(14572283/10000000),(23187402/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[16]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[16]'(by decide)).beta (Fifteen.Seed.band11.val.signs[16]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band11.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band368
