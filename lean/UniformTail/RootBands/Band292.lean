module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band292
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨42083/32000,12961/9600⟩, ⟨-6780124047/20000000000,-24860454839/80000000000⟩, (RationalRange.mk (-26570721719/30000000000) (-13724087911/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (132357/50000) (153907/100000) .defect [⟨(15833175/10000000),(19466364/10000000),(38067202/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (132357/50000) (153907/100000) .defect [⟨(15760641/10000000),(19069501/10000000),(37623637/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (132357/50000) (153907/100000) .defect [⟨(15673228/10000000),(18669674/10000000),(37163422/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (132357/50000) (153907/100000) .defect [⟨(15550675/10000000),(18249052/10000000),(36672113/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (132357/50000) (153907/100000) .defect [⟨(15438380/10000000),(17850771/10000000),(36183747/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (132357/50000) (153907/100000) .defect [⟨(15290858/10000000),(17438910/10000000),(35665165/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (132357/50000) (153907/100000) .defect [⟨(15156712/10000000),(17058510/10000000),(35152440/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (132357/50000) (153907/100000) .defect [⟨(14987504/10000000),(16657633/10000000),(34610349/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (132357/50000) (153907/100000) .defect [⟨(14808430/10000000),(16258949/10000000),(34057633/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (132357/50000) (153907/100000) .defect [⟨(14643042/10000000),(15883270/10000000),(33511705/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (132357/50000) (153907/100000) .defect [⟨(14445299/10000000),(15489289/10000000),(32939137/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (132357/50000) (153907/100000) .defect [⟨(14239261/10000000),(15098316/10000000),(32357662/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (132357/50000) (153907/100000) .defect [⟨(13887388/10000000),(14711253/10000000),(31491220/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (132357/50000) (153907/100000) .defect [⟨(13358658/10000000),(14327007/10000000),(30261747/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[4]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[4]'(by decide)).beta (Fifteen.Seed.band09.val.signs[4]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band09.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band292
