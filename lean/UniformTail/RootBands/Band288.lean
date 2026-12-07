module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band288
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨42083/32000,12961/9600⟩, ⟨-2260041349/5000000000,-6780124047/16000000000⟩, (RationalRange.mk (-760091879/750000000) (-1664722783/1875000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (279167/100000) (33659/25000) .defect [⟨(18914101/10000000),(17008029/10000000),(43631382/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (279167/100000) (33659/25000) .defect [⟨(18865749/10000000),(16977289/10000000),(43417729/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (279167/100000) (33659/25000) .defect [⟨(18793861/10000000),(16889582/10000000),(43187398/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (279167/100000) (33659/25000) .defect [⟨(18720952/10000000),(16767745/10000000),(42956383/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (279167/100000) (33659/25000) .defect [⟨(18668998/10000000),(16665490/10000000),(42740262/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (279167/100000) (33659/25000) .defect [⟨(18593008/10000000),(16543205/10000000),(42507149/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (279167/100000) (33659/25000) .defect [⟨(18538748/10000000),(16441076/10000000),(42289465/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (279167/100000) (33659/25000) .defect [⟨(18461581/10000000),(16319987/10000000),(42055615/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (279167/100000) (33659/25000) .defect [⟨(18382671/10000000),(16198491/10000000),(41820583/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (279167/100000) (33659/25000) .defect [⟨(18325095/10000000),(16096648/10000000),(41600689/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (279167/100000) (33659/25000) .defect [⟨(18245022/10000000),(15976306/10000000),(41364943/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (279167/100000) (33659/25000) .defect [⟨(18065794/10000000),(15856292/10000000),(40943509/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (279167/100000) (33659/25000) .defect [⟨(17896471/10000000),(15754816/10000000),(40515617/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (279167/100000) (33659/25000) .defect [⟨(17703352/10000000),(15634668/10000000),(40068105/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[0]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[0]'(by decide)).beta (Fifteen.Seed.band09.val.signs[0]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band09.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band288
