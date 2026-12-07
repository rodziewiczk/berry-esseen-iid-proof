module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band177
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨22561/19200,19361/16000⟩, ⟨1797177761/80000000000,1797177761/40000000000⟩, (RationalRange.mk (-1643644961/10000000000) (296980669/1000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (187631/100000) (103451/50000) .defect [⟨(4487898/10000000),(16662715/10000000),(13828517/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (187631/100000) (103451/50000) .defect [⟨(4496853/10000000),(16539116/10000000),(14097080/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (187631/100000) (103451/50000) .defect [⟨(4441207/10000000),(16204440/10000000),(14323397/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (187631/100000) (103451/50000) .defect [⟨(4365552/10000000),(15841986/10000000),(14500213/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (187631/100000) (103451/50000) .defect [⟨(4306308/10000000),(15498354/10000000),(14675910/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (187631/100000) (103451/50000) .defect [⟨(4252627/10000000),(15169557/10000000),(14834408/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (187631/100000) (103451/50000) .defect [⟨(4281197/10000000),(15051668/10000000),(15195203/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (187631/100000) (103451/50000) .defect [⟨(4370871/10000000),(14880344/10000000),(15494062/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (187631/100000) (103451/50000) .defect [⟨(4456574/10000000),(14696237/10000000),(15771106/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (187631/100000) (103451/50000) .defect [⟨(4537741/10000000),(14499746/10000000),(16025831/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (187631/100000) (103451/50000) .defect [⟨(4613860/10000000),(14291303/10000000),(16257807/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (187631/100000) (103451/50000) .defect [⟨(4684474/10000000),(14071373/10000000),(16466669/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (187631/100000) (103451/50000) .geometry [⟨(4749181/10000000),(13840457/10000000),(16652117/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (187631/100000) (103451/50000) .geometry [⟨(4773885/10000000),(13599094/10000000),(16695077/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[17]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[17]'(by decide)).beta (Fifteen.Seed.band05.val.signs[17]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band05.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band177
