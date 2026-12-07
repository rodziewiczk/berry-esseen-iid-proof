module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band012
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨1,99361/96000⟩, ⟨-1517409239/40000000000,-4552227717/160000000000⟩, (RationalRange.mk (-3263252783/30000000000) (-693908209/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (86589/50000) (81771/50000) .defect [⟨(2198105/10000000),(11965639/10000000),(11115610/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (86589/50000) (81771/50000) .defect [⟨(2194436/10000000),(11941731/10000000),(11139293/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (86589/50000) (81771/50000) .defect [⟨(2180295/10000000),(11849229/10000000),(11161697/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (86589/50000) (81771/50000) .defect [⟨(2166177/10000000),(11756665/10000000),(11182822/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (86589/50000) (81771/50000) .defect [⟨(2152087/10000000),(11664045/10000000),(11202669/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (86589/50000) (81771/50000) .defect [⟨(2138028/10000000),(11571374/10000000),(11221239/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (86589/50000) (81771/50000) .defect [⟨(2124002/10000000),(11478658/10000000),(11238534/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (86589/50000) (81771/50000) .defect [⟨(2110012/10000000),(11385903/10000000),(11254553/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (86589/50000) (81771/50000) .defect [⟨(2101865/10000000),(11293116/10000000),(11269301/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (86589/50000) (81771/50000) .defect [⟨(2103288/10000000),(11200302/10000000),(11282778/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (86589/50000) (81771/50000) .defect [⟨(2104553/10000000),(11107467/10000000),(11294986/10000000)⟩,⟨(1402919/10000000),(5779946/10000000),(6692953/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (86589/50000) (81771/50000) .defect [⟨(2105653/10000000),(11014619/10000000),(11305930/10000000)⟩,⟨(1399818/10000000),(5727026/10000000),(6689790/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (86589/50000) (81771/50000) .defect [⟨(2106587/10000000),(10921763/10000000),(11315610/10000000)⟩,⟨(1396672/10000000),(5674075/10000000),(6686291/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (86589/50000) (81771/50000) .defect [⟨(2083642/10000000),(10800068/10000000),(11232121/10000000)⟩,⟨(1389084/10000000),(5618712/10000000),(6641488/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[12]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[12]'(by decide)).beta (Fifteen.Seed.band00.val.signs[12]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band00.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band012
