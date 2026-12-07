module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band417
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨139693/96000,71527/48000⟩, ⟨-15637421589/32000000000,-36487317041/80000000000⟩, (RationalRange.mk (-8928515749/7500000000) (-26768507981/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (37907/12500) (149089/100000) .defect [⟨(25879929/10000000),(19652817/10000000),(50425577/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (37907/12500) (149089/100000) .defect [⟨(25696543/10000000),(19424819/10000000),(49853490/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (37907/12500) (149089/100000) .defect [⟨(25503622/10000000),(19169756/10000000),(49278255/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (37907/12500) (149089/100000) .defect [⟨(25278100/10000000),(18894249/10000000),(48686374/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (37907/12500) (149089/100000) .defect [⟨(25077967/10000000),(18641875/10000000),(48111677/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (37907/12500) (149089/100000) .defect [⟨(24842947/10000000),(18367428/10000000),(47518931/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (37907/12500) (149089/100000) .defect [⟨(24603766/10000000),(18093915/10000000),(46926019/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (37907/12500) (149089/100000) .defect [⟨(24388848/10000000),(17842239/10000000),(46349451/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (37907/12500) (149089/100000) .defect [⟨(24141260/10000000),(17570263/10000000),(45755989/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (37907/12500) (149089/100000) .defect [⟨(23890106/10000000),(17299479/10000000),(45162536/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (37907/12500) (149089/100000) .defect [⟨(23662361/10000000),(17049442/10000000),(44584766/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (37907/12500) (149089/100000) .defect [⟨(23356792/10000000),(16780756/10000000),(43918726/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (37907/12500) (149089/100000) .defect [⟨(22740797/10000000),(16513512/10000000),(42774976/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (37907/12500) (149089/100000) .defect [⟨(22109469/10000000),(16248841/10000000),(41596632/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[1]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[1]'(by decide)).beta (Fifteen.Seed.band13.val.signs[1]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band13.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band417
