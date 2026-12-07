module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band322
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨12961/9600,132971/96000⟩, ⟨-16485303331/40000000000,-30615563329/80000000000⟩, (RationalRange.mk (-30174476683/30000000000) (-1282989317/1875000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (279167/100000) (144271/100000) .defect [⟨(19282067/10000000),(18992556/10000000),(43183546/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (279167/100000) (144271/100000) .defect [⟨(19163689/10000000),(18723730/10000000),(42702619/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (279167/100000) (144271/100000) .defect [⟨(19035729/10000000),(18429430/10000000),(42214485/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (279167/100000) (144271/100000) .defect [⟨(18876166/10000000),(18120469/10000000),(41704241/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (279167/100000) (144271/100000) .defect [⟨(18735580/10000000),(17834398/10000000),(41206504/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (279167/100000) (144271/100000) .defect [⟨(18588036/10000000),(17548720/10000000),(40703629/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (279167/100000) (144271/100000) .defect [⟨(18408730/10000000),(17242307/10000000),(40178844/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (279167/100000) (144271/100000) .defect [⟨(18246944/10000000),(16956984/10000000),(39665697/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (279167/100000) (144271/100000) .defect [⟨(18057274/10000000),(16654197/10000000),(39133399/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (279167/100000) (144271/100000) .defect [⟨(17883797/10000000),(16370993/10000000),(38611901/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (279167/100000) (144271/100000) .defect [⟨(17682366/10000000),(16070224/10000000),(38071278/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (279167/100000) (144271/100000) .defect [⟨(17477204/10000000),(15772125/10000000),(37527978/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (279167/100000) (144271/100000) .defect [⟨(17059333/10000000),(15493193/10000000),(36576043/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (279167/100000) (144271/100000) .defect [⟨(16546909/10000000),(15198026/10000000),(35467321/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[2]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[2]'(by decide)).beta (Fifteen.Seed.band10.val.signs[2]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band10.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band322
