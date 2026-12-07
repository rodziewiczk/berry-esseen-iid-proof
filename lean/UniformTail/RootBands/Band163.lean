module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band163
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨22561/19200,19361/16000⟩, ⟨-23363310893/80000000000,-5391533283/20000000000⟩, (RationalRange.mk (-1715028633/2500000000) (-4637279161/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (7369/3125) (69727/50000) .defect [⟨(10452981/10000000),(16403346/10000000),(30723818/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (7369/3125) (69727/50000) .defect [⟨(10422552/10000000),(16246914/10000000),(30536899/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (7369/3125) (69727/50000) .defect [⟨(10388682/10000000),(16018217/10000000),(30343324/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (7369/3125) (69727/50000) .defect [⟨(10369232/10000000),(15810970/10000000),(30160053/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (7369/3125) (69727/50000) .defect [⟨(10316343/10000000),(15571902/10000000),(29942110/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (7369/3125) (69727/50000) .defect [⟨(10289941/10000000),(15373734/10000000),(29746010/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (7369/3125) (69727/50000) .defect [⟨(10242489/10000000),(15156292/10000000),(29527199/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (7369/3125) (69727/50000) .defect [⟨(10180921/10000000),(14927390/10000000),(29292354/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (7369/3125) (69727/50000) .defect [⟨(10127184/10000000),(14711402/10000000),(29062104/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (7369/3125) (69727/50000) .defect [⟨(10087595/10000000),(14515210/10000000),(28842389/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (7369/3125) (69727/50000) .defect [⟨(10027688/10000000),(14300650/10000000),(28601150/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (7369/3125) (69727/50000) .defect [⟨(9955087/10000000),(14076210/10000000),(28345611/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (7369/3125) (69727/50000) .defect [⟨(9845718/10000000),(13863520/10000000),(27980718/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (7369/3125) (69727/50000) .defect [⟨(9649965/10000000),(13642302/10000000),(27404863/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[3]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[3]'(by decide)).beta (Fifteen.Seed.band05.val.signs[3]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band05.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band163
