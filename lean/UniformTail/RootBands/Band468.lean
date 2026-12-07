module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band468
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨268065747/2000000000,268065747/1600000000⟩, (RationalRange.mk (-2274160341/10000000000) (8222326571/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (56543/25000) (288803/100000) .defect [⟨(11774178/10000000),(23121430/10000000),(18484054/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (56543/25000) (288803/100000) .defect [⟨(12054107/10000000),(23257879/10000000),(19254169/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (56543/25000) (288803/100000) .defect [⟨(12026755/10000000),(22781151/10000000),(19922685/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (56543/25000) (288803/100000) .defect [⟨(12066959/10000000),(22356738/10000000),(20565878/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (56543/25000) (288803/100000) .defect [⟨(12114294/10000000),(22271921/10000000),(21480874/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (56543/25000) (288803/100000) .defect [⟨(12183607/10000000),(22184015/10000000),(22380270/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (56543/25000) (288803/100000) .defect [⟨(12659256/10000000),(22048953/10000000),(23214614/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (56543/25000) (288803/100000) .defect [⟨(13099921/10000000),(21850259/10000000),(23963491/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (56543/25000) (288803/100000) .defect [⟨(13478806/10000000),(21582819/10000000),(24618912/10000000)⟩,⟨(9249088/10000000),(12497963/10000000),(15811769/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (56543/25000) (288803/100000) .defect [⟨(13870257/10000000),(21301393/10000000),(25229092/10000000)⟩,⟨(9528431/10000000),(12211056/10000000),(16255289/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (56543/25000) (288803/100000) .defect [⟨(14188199/10000000),(20953108/10000000),(25741098/10000000)⟩,⟨(9682458/10000000),(11900828/10000000),(16419894/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (56543/25000) (288803/100000) .defect [⟨(14477798/10000000),(20572695/10000000),(26184116/10000000)⟩,⟨(9683300/10000000),(11575673/10000000),(16270141/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (56543/25000) (288803/100000) .defect [⟨(14719068/10000000),(20150904/10000000),(26546739/10000000)⟩,⟨(9651816/10000000),(11234862/10000000),(16055357/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (56543/25000) (288803/100000) .geometry [⟨(14883869/10000000),(19672401/10000000),(26812933/10000000)⟩,⟨(9314848/10000000),(10873105/10000000),(15204015/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[20]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[20]'(by decide)).beta (Fifteen.Seed.band14.val.signs[20]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band468
