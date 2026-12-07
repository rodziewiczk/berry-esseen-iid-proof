module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band393
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨11361/8000,139693/96000⟩, ⟨-35384973757/160000000000,-15164988753/80000000000⟩, (RationalRange.mk (-6248519147/7500000000) (209192269/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (132357/50000) (211719/100000) .defect [⟨(15094886/10000000),(22583175/10000000),(34092523/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (132357/50000) (211719/100000) .defect [⟨(15212817/10000000),(21910225/10000000),(33862876/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (132357/50000) (211719/100000) .defect [⟨(15325467/10000000),(21257730/10000000),(33594915/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (132357/50000) (211719/100000) .defect [⟨(15369305/10000000),(20573355/10000000),(33248646/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (132357/50000) (211719/100000) .defect [⟨(15373914/10000000),(19883970/10000000),(32848729/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (132357/50000) (211719/100000) .defect [⟨(15306925/10000000),(19163766/10000000),(32376957/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (132357/50000) (211719/100000) .defect [⟨(15231292/10000000),(18466375/10000000),(31878412/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (132357/50000) (211719/100000) .defect [⟨(15095135/10000000),(17756838/10000000),(31321071/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (132357/50000) (211719/100000) .defect [⟨(14920728/10000000),(17061585/10000000),(30721877/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (132357/50000) (211719/100000) .defect [⟨(14713663/10000000),(16369353/10000000),(30086246/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (132357/50000) (211719/100000) .defect [⟨(14475724/10000000),(15681689/10000000),(29416798/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (132357/50000) (211719/100000) .defect [⟨(14182791/10000000),(14979488/10000000),(28699127/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (132357/50000) (211719/100000) .defect [⟨(13864058/10000000),(14285841/10000000),(27953106/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (132357/50000) (211719/100000) .defect [⟨(13123682/10000000),(13604917/10000000),(26477362/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[9]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[9]'(by decide)).beta (Fifteen.Seed.band12.val.signs[9]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band12.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band393
