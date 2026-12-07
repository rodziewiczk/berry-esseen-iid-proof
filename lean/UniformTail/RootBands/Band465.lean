module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band465
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨268065747/8000000000,268065747/4000000000⟩, (RationalRange.mk (-2282084267/5000000000) (3263683047/5000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (77/32) (274349/100000) .defect [⟨(10259094/10000000),(22670243/10000000),(21290269/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (77/32) (274349/100000) .defect [⟨(10369965/10000000),(22446928/10000000),(22011819/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (77/32) (274349/100000) .defect [⟨(10502733/10000000),(21868798/10000000),(22594898/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (77/32) (274349/100000) .defect [⟨(10891141/10000000),(21273097/10000000),(23077911/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (77/32) (274349/100000) .defect [⟨(11253644/10000000),(20658506/10000000),(23459970/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (77/32) (274349/100000) .defect [⟨(11583929/10000000),(20032696/10000000),(23745275/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (77/32) (274349/100000) .defect [⟨(11922536/10000000),(19512762/10000000),(24079492/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (77/32) (274349/100000) .defect [⟨(12327274/10000000),(19248386/10000000),(24736587/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (77/32) (274349/100000) .defect [⟨(12688191/10000000),(18931834/10000000),(25308149/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (77/32) (274349/100000) .defect [⟨(13007969/10000000),(18570661/10000000),(25797387/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (77/32) (274349/100000) .defect [⟨(13250005/10000000),(18142653/10000000),(26182291/10000000)⟩,⟨(7688976/10000000),(10093934/10000000),(15090426/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (77/32) (274349/100000) .defect [⟨(13411163/10000000),(17649955/10000000),(26462387/10000000)⟩,⟨(7631515/10000000),(9712674/10000000),(14816796/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (77/32) (274349/100000) .defect [⟨(13553973/10000000),(17158761/10000000),(26677875/10000000)⟩,⟨(7537353/10000000),(9321043/10000000),(14474341/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (77/32) (274349/100000) .geometry [⟨(13583765/10000000),(16611103/10000000),(26740520/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[17]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[17]'(by decide)).beta (Fifteen.Seed.band14.val.signs[17]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band465
