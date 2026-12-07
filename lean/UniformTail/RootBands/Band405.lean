module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band405
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨11361/8000,139693/96000⟩, ⟨5054996251/32000000000,15164988753/80000000000⟩, (RationalRange.mk (-1457908891/15000000000) (11792962843/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (103451/50000) (279167/100000) .defect [⟨(10567151/10000000),(21980741/10000000),(16521975/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (103451/50000) (279167/100000) .defect [⟨(10814667/10000000),(22198823/10000000),(17132776/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (103451/50000) (279167/100000) .defect [⟨(10891160/10000000),(22033164/10000000),(17871436/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (103451/50000) (279167/100000) .defect [⟨(10980025/10000000),(22027310/10000000),(18735378/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (103451/50000) (279167/100000) .defect [⟨(11052897/10000000),(21986352/10000000),(19563172/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (103451/50000) (279167/100000) .defect [⟨(11082745/10000000),(21891009/10000000),(20329931/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (103451/50000) (279167/100000) .defect [⟨(11125172/10000000),(21781299/10000000),(21072830/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (103451/50000) (279167/100000) .defect [⟨(11125384/10000000),(21617950/10000000),(21747752/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (103451/50000) (279167/100000) .defect [⟨(11428046/10000000),(21421665/10000000),(22372493/10000000)⟩,⟨(8203788/10000000),(12239102/10000000),(14474131/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (103451/50000) (279167/100000) .defect [⟨(11709540/10000000),(21168801/10000000),(22921052/10000000)⟩,⟨(8417671/10000000),(11998262/10000000),(14853082/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (103451/50000) (279167/100000) .defect [⟨(11977453/10000000),(20887590/10000000),(23418504/10000000)⟩,⟨(8604190/10000000),(11745242/10000000),(15152518/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (103451/50000) (279167/100000) .defect [⟨(12254057/10000000),(20597551/10000000),(23880376/10000000)⟩,⟨(8631869/10000000),(11483033/10000000),(15070986/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (103451/50000) (279167/100000) .defect [⟨(12441508/10000000),(20231091/10000000),(24240864/10000000)⟩,⟨(8629464/10000000),(11202545/10000000),(14916697/10000000)⟩,⟨(8087072/10000000),(10523304/10000000),(13327608/10000000)⟩,⟨(8032276/10000000),(10436551/10000000),(13147028/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (103451/50000) (279167/100000) .geometry [⟨(12632251/10000000),(19858086/10000000),(24563258/10000000)⟩,⟨(8360649/10000000),(10904442/10000000),(14151262/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[21]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[21]'(by decide)).beta (Fifteen.Seed.band12.val.signs[21]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band12.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band405
