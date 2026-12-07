module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band263
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨15361/12000,42083/32000⟩, ⟨-38845303281/160000000000,-4316144809/20000000000⟩, (RationalRange.mk (-1448064339/2000000000) (-1987661107/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (245443/100000) (4209/2500) .defect [⟨(11755517/10000000),(19446832/10000000),(31192473/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (245443/100000) (4209/2500) .defect [⟨(11759729/10000000),(18971614/10000000),(30936219/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (245443/100000) (4209/2500) .defect [⟨(11770432/10000000),(18519039/10000000),(30669151/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (245443/100000) (4209/2500) .defect [⟨(11739505/10000000),(18040003/10000000),(30352309/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (245443/100000) (4209/2500) .defect [⟨(11693431/10000000),(17562060/10000000),(30009234/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (245443/100000) (4209/2500) .defect [⟨(11607235/10000000),(17060051/10000000),(29620581/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (245443/100000) (4209/2500) .defect [⟨(11529558/10000000),(16583539/10000000),(29227288/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (245443/100000) (4209/2500) .defect [⟨(11435658/10000000),(16120445/10000000),(28809887/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (245443/100000) (4209/2500) .defect [⟨(11306006/10000000),(15642306/10000000),(28353380/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (245443/100000) (4209/2500) .defect [⟨(11183719/10000000),(15186790/10000000),(27893426/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (245443/100000) (4209/2500) .defect [⟨(11026546/10000000),(14712883/10000000),(27396437/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (245443/100000) (4209/2500) .defect [⟨(10858041/10000000),(14243244/10000000),(26881986/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (245443/100000) (4209/2500) .defect [⟨(10661477/10000000),(13776906/10000000),(26314471/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (245443/100000) (4209/2500) .defect [⟨(10201187/10000000),(13315158/10000000),(25154274/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[7]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[7]'(by decide)).beta (Fifteen.Seed.band08.val.signs[7]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band08.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band263
