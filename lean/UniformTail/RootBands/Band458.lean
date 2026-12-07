module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band458
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨-804197241/4000000000,-268065747/1600000000⟩, (RationalRange.mk (-8735285387/10000000000) (11129669/78125000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (274349/100000) (23099/10000) .defect [⟨(16614871/10000000),(24057439/10000000),(34893761/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (274349/100000) (23099/10000) .defect [⟨(16865229/10000000),(23331054/10000000),(34753076/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (274349/100000) (23099/10000) .defect [⟨(17062055/10000000),(22590494/10000000),(34528285/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (274349/100000) (23099/10000) .defect [⟨(17171630/10000000),(21813209/10000000),(34205349/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (274349/100000) (23099/10000) .defect [⟨(17226329/10000000),(21027219/10000000),(33811306/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (274349/100000) (23099/10000) .defect [⟨(17219119/10000000),(20229280/10000000),(33347041/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (274349/100000) (23099/10000) .defect [⟨(17127524/10000000),(19404114/10000000),(32803643/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (274349/100000) (23099/10000) .defect [⟨(17022646/10000000),(18609091/10000000),(32227698/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (274349/100000) (23099/10000) .defect [⟨(16830553/10000000),(17809416/10000000),(31578096/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (274349/100000) (23099/10000) .defect [⟨(16561762/10000000),(16990677/10000000),(30864049/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (274349/100000) (23099/10000) .defect [⟨(16279784/10000000),(16199337/10000000),(30125082/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (274349/100000) (23099/10000) .defect [⟨(15927792/10000000),(15394320/10000000),(29329459/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (274349/100000) (23099/10000) .defect [⟨(15578626/10000000),(14641527/10000000),(28524104/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (274349/100000) (23099/10000) .defect [⟨(14915745/10000000),(14068356/10000000),(27556896/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[10]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[10]'(by decide)).beta (Fifteen.Seed.band14.val.signs[10]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band458
