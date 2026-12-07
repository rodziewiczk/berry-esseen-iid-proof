module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band016
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨1,99361/96000⟩, ⟨0,1517409239/160000000000⟩, (RationalRange.mk (-3361/96000) (100957433/1875000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1949376/10000000),(11771793/10000000),(9274852/10000000)⟩,⟨(1055815/10000000),(5737580/10000000),(5348583/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1962776/10000000),(11795147/10000000),(9334325/10000000)⟩,⟨(1053240/10000000),(5743110/10000000),(5395678/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1949726/10000000),(11715658/10000000),(9361762/10000000)⟩,⟨(1046966/10000000),(5706740/10000000),(5437935/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1933834/10000000),(11618908/10000000),(9387996/10000000)⟩,⟨(1039860/10000000),(5660784/10000000),(5479208/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1917955/10000000),(11522030/10000000),(9413024/10000000)⟩,⟨(1032762/10000000),(5614637/10000000),(5520002/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1902296/10000000),(11426275/10000000),(9436848/10000000)⟩,⟨(1025723/10000000),(5568880/10000000),(5550307/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1896653/10000000),(11363645/10000000),(9489387/10000000)⟩,⟨(1031229/10000000),(5533241/10000000),(5592236/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1891873/10000000),(11314739/10000000),(9552234/10000000)⟩,⟨(1039179/10000000),(5497557/10000000),(5635102/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1887045/10000000),(11265221/10000000),(9614001/10000000)⟩,⟨(1047167/10000000),(5461932/10000000),(5677506/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1882172/10000000),(11215100/10000000),(9674678/10000000)⟩,⟨(1054424/10000000),(5426435/10000000),(5710817/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1877257/10000000),(11164382/10000000),(9734253/10000000)⟩,⟨(1060533/10000000),(5390883/10000000),(5730845/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1872305/10000000),(11113076/10000000),(9792717/10000000)⟩,⟨(1066583/10000000),(5355284/10000000),(5750185/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1867320/10000000),(11061190/10000000),(9834796/10000000)⟩,⟨(1071700/10000000),(5319646/10000000),(5759596/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1862305/10000000),(11008731/10000000),(9813963/10000000)⟩,⟨(1070635/10000000),(5283897/10000000),(5701793/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[16]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[16]'(by decide)).beta (Fifteen.Seed.band00.val.signs[16]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band00.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band016
