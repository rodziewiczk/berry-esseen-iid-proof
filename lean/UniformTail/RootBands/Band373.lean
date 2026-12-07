module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band373
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨132971/96000,11361/8000⟩, ⟨4887919639/32000000000,14663758917/80000000000⟩, (RationalRange.mk (-151039239/2000000000) (185406443/250000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (50521/25000) (67383/25000) .defect [⟨(9820171/10000000),(21478187/10000000),(15960006/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (50521/25000) (67383/25000) .defect [⟨(10051120/10000000),(21680714/10000000),(16527195/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (50521/25000) (67383/25000) .defect [⟨(10131344/10000000),(21599960/10000000),(17259279/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (50521/25000) (67383/25000) .defect [⟨(10184792/10000000),(21565520/10000000),(18032496/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (50521/25000) (67383/25000) .defect [⟨(10249785/10000000),(21518721/10000000),(18793690/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (50521/25000) (67383/25000) .defect [⟨(10275540/10000000),(21421175/10000000),(19497639/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (50521/25000) (67383/25000) .defect [⟨(10288286/10000000),(21292798/10000000),(20161874/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (50521/25000) (67383/25000) .defect [⟨(10258549/10000000),(21111342/10000000),(20760565/10000000)⟩,⟨(7253404/10000000),(12116160/10000000),(13272621/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (50521/25000) (67383/25000) .defect [⟨(10339508/10000000),(20922805/10000000),(21337319/10000000)⟩,⟨(7449180/10000000),(11870036/10000000),(13683432/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (50521/25000) (67383/25000) .defect [⟨(10583256/10000000),(20681944/10000000),(21844126/10000000)⟩,⟨(7625796/10000000),(11640347/10000000),(14020040/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (50521/25000) (67383/25000) .defect [⟨(10843603/10000000),(20436504/10000000),(22325430/10000000)⟩,⟨(7774700/10000000),(11403344/10000000),(14264482/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (50521/25000) (67383/25000) .defect [⟨(11055166/10000000),(20139797/10000000),(22733621/10000000)⟩,⟨(7796883/10000000),(11151584/10000000),(14181321/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (50521/25000) (67383/25000) .live [⟨(11218747/10000000),(19794950/10000000),(23070421/10000000)⟩,⟨(7799848/10000000),(10886831/10000000),(14049949/10000000)⟩,⟨(7387945/10000000),(10282222/10000000),(12706811/10000000)⟩,⟨(7351471/10000000),(10215416/10000000),(12573700/10000000)⟩,⟨(7348329/10000000),(10209339/10000000),(12561949/10000000)⟩,⟨(7348058/10000000),(10208811/10000000),(12560933/10000000)⟩,⟨(7348035/10000000),(10208765/10000000),(12560846/10000000)⟩,⟨(7348033/10000000),(10208761/10000000),(12560838/10000000)⟩] (.live ⟨⟨16651979663053284999/41068684781875000000,24416705118821715001/57614799080937500000⟩,⟨65709895651/79061220016,184367357059/158122440032⟩,⟨(7348033/10000000),(10208761/10000000),(12560838/10000000)⟩⟩))
  | ⟨13, _⟩ => (RootProjection.mk (50521/25000) (67383/25000) .geometry [⟨(11392906/10000000),(19449361/10000000),(23378424/10000000)⟩,⟨(7616482/10000000),(10613268/10000000),(13429129/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[21]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[21]'(by decide)).beta (Fifteen.Seed.band11.val.signs[21]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band11.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band373
