module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band229
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨119527/96000,15361/12000⟩, ⟨-45056264341/160000000000,-4096024031/16000000000⟩, (RationalRange.mk (-1391663617/1875000000) (-2638784687/7500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (245443/100000) (153907/100000) .defect [⟨(11985612/10000000),(18340476/10000000),(32428517/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (245443/100000) (153907/100000) .defect [⟨(11978347/10000000),(18015285/10000000),(32164756/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (245443/100000) (153907/100000) .defect [⟨(11938496/10000000),(17641652/10000000),(31864464/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (245443/100000) (153907/100000) .defect [⟨(11887645/10000000),(17267512/10000000),(31546871/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (245443/100000) (153907/100000) .defect [⟨(11827835/10000000),(16895066/10000000),(31214246/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (245443/100000) (153907/100000) .defect [⟨(11757571/10000000),(16522736/10000000),(30865810/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (245443/100000) (153907/100000) .defect [⟨(11678746/10000000),(16160627/10000000),(30503601/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (245443/100000) (153907/100000) .defect [⟨(11569016/10000000),(15783334/10000000),(30109302/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (245443/100000) (153907/100000) .defect [⟨(11472482/10000000),(15429518/10000000),(29720261/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (245443/100000) (153907/100000) .defect [⟨(11366831/10000000),(15076559/10000000),(29318070/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (245443/100000) (153907/100000) .defect [⟨(11233313/10000000),(14705658/10000000),(28887387/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (245443/100000) (153907/100000) .defect [⟨(11104463/10000000),(14349237/10000000),(28455634/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (245443/100000) (153907/100000) .defect [⟨(10897512/10000000),(13973392/10000000),(27882170/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (245443/100000) (153907/100000) .defect [⟨(10526582/10000000),(13613850/10000000),(26905964/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[5]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[5]'(by decide)).beta (Fifteen.Seed.band07.val.signs[5]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band07.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band229
