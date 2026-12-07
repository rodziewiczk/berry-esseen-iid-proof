module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band396
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨11361/8000,139693/96000⟩, ⟨-5054996251/40000000000,-15164988753/160000000000⟩, (RationalRange.mk (-4114476439/6000000000) (1883771159/7500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (255079/100000) (23099/10000) .defect [⟨(11688100/10000000),(22374071/10000000),(28090979/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (255079/100000) (23099/10000) .defect [⟨(11934932/10000000),(21708659/10000000),(28226903/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (255079/100000) (23099/10000) .defect [⟨(12175718/10000000),(21055396/10000000),(28299552/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (255079/100000) (23099/10000) .defect [⟨(12350193/10000000),(20366159/10000000),(28270091/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (255079/100000) (23099/10000) .defect [⟨(12485636/10000000),(19668260/10000000),(28165727/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (255079/100000) (23099/10000) .defect [⟨(12552098/10000000),(18939061/10000000),(27970650/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (255079/100000) (23099/10000) .defect [⟨(12607016/10000000),(18229954/10000000),(27730780/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (255079/100000) (23099/10000) .defect [⟨(12588380/10000000),(17490036/10000000),(27406581/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (255079/100000) (23099/10000) .defect [⟨(12502185/10000000),(16741979/10000000),(27006520/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (255079/100000) (23099/10000) .defect [⟨(12409799/10000000),(16029400/10000000),(26575903/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (255079/100000) (23099/10000) .defect [⟨(12268668/10000000),(15321209/10000000),(26089552/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (255079/100000) (23099/10000) .defect [⟨(12231003/10000000),(14812538/10000000),(25974934/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (255079/100000) (23099/10000) .defect [⟨(12186323/10000000),(14334562/10000000),(25922665/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (255079/100000) (23099/10000) .defect [⟨(11872246/10000000),(13834778/10000000),(25386942/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[12]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[12]'(by decide)).beta (Fifteen.Seed.band12.val.signs[12]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band12.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band396
