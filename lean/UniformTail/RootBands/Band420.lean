module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band420
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨139693/96000,71527/48000⟩, ⟨-15637421589/40000000000,-57337212493/160000000000⟩, (RationalRange.mk (-16306681661/15000000000) (-113965591/234375000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (14681/5000) (4209/2500) .defect [⟨(22916859/10000000),(22114970/10000000),(45768263/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (14681/5000) (4209/2500) .defect [⟨(22718420/10000000),(21564204/10000000),(44976965/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (14681/5000) (4209/2500) .defect [⟨(22495715/10000000),(21012574/10000000),(44170879/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (14681/5000) (4209/2500) .defect [⟨(22250007/10000000),(20460951/10000000),(43351195/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (14681/5000) (4209/2500) .defect [⟨(21987059/10000000),(19913680/10000000),(42521694/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (14681/5000) (4209/2500) .defect [⟨(21666087/10000000),(19347827/10000000),(41658435/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (14681/5000) (4209/2500) .defect [⟨(21362227/10000000),(18821202/10000000),(40806242/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (14681/5000) (4209/2500) .defect [⟨(21005436/10000000),(18270652/10000000),(39923708/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (14681/5000) (4209/2500) .defect [⟨(20665789/10000000),(17748231/10000000),(39052393/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (14681/5000) (4209/2500) .defect [⟨(20278222/10000000),(17205268/10000000),(38153820/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (14681/5000) (4209/2500) .defect [⟨(19880171/10000000),(16669225/10000000),(37250103/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (14681/5000) (4209/2500) .defect [⟨(19470081/10000000),(16138540/10000000),(36340256/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (14681/5000) (4209/2500) .defect [⟨(18653636/10000000),(15595009/10000000),(34812489/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (14681/5000) (4209/2500) .defect [⟨(17658828/10000000),(15077495/10000000),(32934988/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[4]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[4]'(by decide)).beta (Fifteen.Seed.band13.val.signs[4]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band13.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band420
