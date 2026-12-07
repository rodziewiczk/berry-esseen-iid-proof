module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band015
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨1,99361/96000⟩, ⟨-1517409239/160000000000,0⟩, (RationalRange.mk (-100957433/1875000000) (3361/96000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1945402/10000000),(11690969/10000000),(9589447/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1944587/10000000),(11685436/10000000),(9617969/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1931940/10000000),(11606949/10000000),(9645266/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1916400/10000000),(11510431/10000000),(9671336/10000000)⟩,⟨(1045798/10000000),(5618605/10000000),(5585494/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1900876/10000000),(11413785/10000000),(9696175/10000000)⟩,⟨(1043086/10000000),(5572588/10000000),(5627535/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1885369/10000000),(11317016/10000000),(9719780/10000000)⟩,⟨(1042354/10000000),(5526389/10000000),(5656098/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1869884/10000000),(11220130/10000000),(9742149/10000000)⟩,⟨(1040930/10000000),(5469956/10000000),(5675428/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1854422/10000000),(11123135/10000000),(9763280/10000000)⟩,⟨(1039529/10000000),(5411352/10000000),(5694389/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1839341/10000000),(11027662/10000000),(9783498/10000000)⟩,⟨(1038304/10000000),(5353794/10000000),(5713379/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1834209/10000000),(10965737/10000000),(9833461/10000000)⟩,⟨(1045357/10000000),(5318444/10000000),(5743496/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1829665/10000000),(10915692/10000000),(9893251/10000000)⟩,⟨(1051498/10000000),(5283286/10000000),(5763495/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1825087/10000000),(10865060/10000000),(9951915/10000000)⟩,⟨(1057578/10000000),(5248334/10000000),(5782803/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1820479/10000000),(10813850/10000000),(9994643/10000000)⟩,⟨(1062728/10000000),(5213372/10000000),(5792456/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (4209/2500) (4209/2500) .defect [⟨(1801664/10000000),(10731864/10000000),(9943289/10000000)⟩,⟨(1063000/10000000),(5177124/10000000),(5750545/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[15]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[15]'(by decide)).beta (Fifteen.Seed.band00.val.signs[15]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band00.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band015
