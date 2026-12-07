module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band419
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨139693/96000,71527/48000⟩, ⟨-67762160219/160000000000,-15637421589/40000000000⟩, (RationalRange.mk (-8424627571/7500000000) (-18355068137/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (149219/50000) (81771/50000) .defect [⟨(24085425/10000000),(21501189/10000000),(47564834/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (149219/50000) (81771/50000) .defect [⟨(23860726/10000000),(21023736/10000000),(46786456/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (149219/50000) (81771/50000) .defect [⟨(23618954/10000000),(20546386/10000000),(46000438/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (149219/50000) (81771/50000) .defect [⟨(23365292/10000000),(20073083/10000000),(45209943/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (149219/50000) (81771/50000) .defect [⟨(23091590/10000000),(19605134/10000000),(44410218/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (149219/50000) (81771/50000) .defect [⟨(22775388/10000000),(19125517/10000000),(43588113/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (149219/50000) (81771/50000) .defect [⟨(22473605/10000000),(18668580/10000000),(42777112/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (149219/50000) (81771/50000) .defect [⟨(22158773/10000000),(18213366/10000000),(41961014/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (149219/50000) (81771/50000) .defect [⟨(21805273/10000000),(17740775/10000000),(41124747/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (149219/50000) (81771/50000) .defect [⟨(21441454/10000000),(17271710/10000000),(40284860/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (149219/50000) (81771/50000) .defect [⟨(21093494/10000000),(16825013/10000000),(39456641/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (149219/50000) (81771/50000) .defect [⟨(20711109/10000000),(16363640/10000000),(38610433/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (149219/50000) (81771/50000) .defect [⟨(19911573/10000000),(15905757/10000000),(37113243/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (149219/50000) (81771/50000) .defect [⟨(18975668/10000000),(15454266/10000000),(35369648/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[3]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[3]'(by decide)).beta (Fifteen.Seed.band13.val.signs[3]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band13.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band419
