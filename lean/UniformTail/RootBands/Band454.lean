module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band454
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨-268065747/800000000,-2412591723/8000000000⟩, (RationalRange.mk (-10559130859/10000000000) (-503324519/2000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (14681/5000) (98633/50000) .defect [⟨(22309047/10000000),(23766564/10000000),(43704836/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (14681/5000) (98633/50000) .defect [⟨(22255761/10000000),(23093373/10000000),(42999199/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (14681/5000) (98633/50000) .defect [⟨(22119235/10000000),(22383710/10000000),(42235740/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (14681/5000) (98633/50000) .defect [⟨(21942686/10000000),(21671551/10000000),(41442049/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (14681/5000) (98633/50000) .defect [⟨(21696436/10000000),(20934756/10000000),(40602494/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (14681/5000) (98633/50000) .defect [⟨(21446084/10000000),(20222997/10000000),(39756206/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (14681/5000) (98633/50000) .defect [⟨(21131126/10000000),(19495493/10000000),(38869335/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (14681/5000) (98633/50000) .defect [⟨(20814167/10000000),(18811283/10000000),(37978462/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (14681/5000) (98633/50000) .defect [⟨(20437566/10000000),(18109635/10000000),(37051319/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (14681/5000) (98633/50000) .defect [⟨(20001459/10000000),(17390728/10000000),(36088484/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (14681/5000) (98633/50000) .defect [⟨(19573822/10000000),(16702482/10000000),(35128821/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (14681/5000) (98633/50000) .defect [⟨(19096837/10000000),(16003587/10000000),(34139624/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (14681/5000) (98633/50000) .defect [⟨(18421072/10000000),(15331688/10000000),(32840063/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (14681/5000) (98633/50000) .defect [⟨(17289151/10000000),(14654864/10000000),(30838146/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[6]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[6]'(by decide)).beta (Fifteen.Seed.band14.val.signs[6]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band454
