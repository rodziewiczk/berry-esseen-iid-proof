module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band391
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨11361/8000,139693/96000⟩, ⟨-45494966259/160000000000,-5054996251/20000000000⟩, (RationalRange.mk (-3453450577/3750000000) (-2503677629/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (274349/100000) (6014/3125) .defect [⟨(17531870/10000000),(22487023/10000000),(38185820/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (274349/100000) (6014/3125) .defect [⟨(17511514/10000000),(21825722/10000000),(37691875/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (274349/100000) (6014/3125) .defect [⟨(17489558/10000000),(21188936/10000000),(37178768/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (274349/100000) (6014/3125) .defect [⟨(17432357/10000000),(20548580/10000000),(36626173/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (274349/100000) (6014/3125) .defect [⟨(17307966/10000000),(19878638/10000000),(36015517/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (274349/100000) (6014/3125) .defect [⟨(17151536/10000000),(19208920/10000000),(35371828/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (274349/100000) (6014/3125) .defect [⟨(16964368/10000000),(18540627/10000000),(34697463/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (274349/100000) (6014/3125) .defect [⟨(16747910/10000000),(17893961/10000000),(33994637/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (274349/100000) (6014/3125) .defect [⟨(16477062/10000000),(17231779/10000000),(33248425/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (274349/100000) (6014/3125) .defect [⟨(16207282/10000000),(16594901/10000000),(32495126/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (274349/100000) (6014/3125) .defect [⟨(15887605/10000000),(15943008/10000000),(31702944/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (274349/100000) (6014/3125) .defect [⟨(15546602/10000000),(15298243/10000000),(30890630/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (274349/100000) (6014/3125) .defect [⟨(15113583/10000000),(14661735/10000000),(29934872/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (274349/100000) (6014/3125) .defect [⟨(14253876/10000000),(14034601/10000000),(28229681/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[7]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[7]'(by decide)).beta (Fifteen.Seed.band12.val.signs[7]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band12.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band391
