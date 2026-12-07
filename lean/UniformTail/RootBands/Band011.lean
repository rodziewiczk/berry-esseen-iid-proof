module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band011
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨1,99361/96000⟩, ⟨-1517409239/32000000000,-1517409239/40000000000⟩, (RationalRange.mk (-3797340581/30000000000) (-323063497/7500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (86589/50000) (39681/25000) .defect [⟨(2281444/10000000),(12022047/10000000),(11620999/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (86589/50000) (39681/25000) .defect [⟨(2278523/10000000),(12003238/10000000),(11641200/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (86589/50000) (39681/25000) .defect [⟨(2265096/10000000),(11913616/10000000),(11660124/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (86589/50000) (39681/25000) .defect [⟨(2251693/10000000),(11823939/10000000),(11677773/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (86589/50000) (39681/25000) .defect [⟨(2241910/10000000),(11734211/10000000),(11694150/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (86589/50000) (39681/25000) .defect [⟨(2243781/10000000),(11644439/10000000),(11709255/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (86589/50000) (39681/25000) .defect [⟨(2245496/10000000),(11554628/10000000),(11723092/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (86589/50000) (39681/25000) .defect [⟨(2247050/10000000),(11464784/10000000),(11735663/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (86589/50000) (39681/25000) .defect [⟨(2248441/10000000),(11374913/10000000),(11746970/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (86589/50000) (39681/25000) .defect [⟨(2249663/10000000),(11285020/10000000),(11757017/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (86589/50000) (39681/25000) .defect [⟨(2236532/10000000),(11166921/10000000),(11738193/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (86589/50000) (39681/25000) .defect [⟨(2237408/10000000),(11076950/10000000),(11745777/10000000)⟩,⟨(1524841/10000000),(5899300/10000000),(6999363/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (86589/50000) (39681/25000) .defect [⟨(2238104/10000000),(10986975/10000000),(11752109/10000000)⟩,⟨(1521744/10000000),(5848135/10000000),(6995220/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (86589/50000) (39681/25000) .defect [⟨(2228096/10000000),(10898074/10000000),(11689084/10000000)⟩,⟨(1513975/10000000),(5795690/10000000),(6949450/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[11]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[11]'(by decide)).beta (Fifteen.Seed.band00.val.signs[11]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band00.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band011
