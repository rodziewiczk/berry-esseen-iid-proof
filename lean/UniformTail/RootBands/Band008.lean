module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band008
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨1,99361/96000⟩, ⟨-1517409239/20000000000,-10621864673/160000000000⟩, (RationalRange.mk (-5355790643/30000000000) (-3140528311/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (35599/20000) (153907/100000) .defect [⟨(2692618/10000000),(12173077/10000000),(13150682/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (35599/20000) (153907/100000) .defect [⟨(2694929/10000000),(12162678/10000000),(13162701/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (35599/20000) (153907/100000) .defect [⟨(2697096/10000000),(12092970/10000000),(13173675/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (35599/20000) (153907/100000) .defect [⟨(2699117/10000000),(12013818/10000000),(13183606/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (35599/20000) (153907/100000) .defect [⟨(2700989/10000000),(11934668/10000000),(13192498/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (35599/20000) (153907/100000) .defect [⟨(2702709/10000000),(11855524/10000000),(13200353/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (35599/20000) (153907/100000) .defect [⟨(2690094/10000000),(11749564/10000000),(13181521/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (35599/20000) (153907/100000) .defect [⟨(2691502/10000000),(11670415/10000000),(13187356/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (35599/20000) (153907/100000) .defect [⟨(2692752/10000000),(11591284/10000000),(13192164/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (35599/20000) (153907/100000) .defect [⟨(2693840/10000000),(11512175/10000000),(13195949/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (35599/20000) (153907/100000) .defect [⟨(2694765/10000000),(11433091/10000000),(13198714/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (35599/20000) (153907/100000) .defect [⟨(2695524/10000000),(11354038/10000000),(13200464/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (35599/20000) (153907/100000) .defect [⟨(2694457/10000000),(11275466/10000000),(13191410/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (35599/20000) (153907/100000) .defect [⟨(2682365/10000000),(11200152/10000000),(13117185/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[8]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[8]'(by decide)).beta (Fifteen.Seed.band00.val.signs[8]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band00.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band008
