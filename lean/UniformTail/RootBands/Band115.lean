module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band115
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨35361/32000,27361/24000⟩, ⟨2230590093/40000000000,743530031/10000000000⟩, (RationalRange.mk (-354979513/15000000000) (1685046139/6000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (86589/50000) (98633/50000) .defect [⟨(4007010/10000000),(15876782/10000000),(11611159/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (86589/50000) (98633/50000) .defect [⟨(4022453/10000000),(15817288/10000000),(11787721/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (86589/50000) (98633/50000) .defect [⟨(4008894/10000000),(15712839/10000000),(12027135/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (86589/50000) (98633/50000) .defect [⟨(4018432/10000000),(15644055/10000000),(12299831/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (86589/50000) (98633/50000) .defect [⟨(4002468/10000000),(15536027/10000000),(12529645/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (86589/50000) (98633/50000) .defect [⟨(3985028/10000000),(15421220/10000000),(12753960/10000000)⟩,⟨(2514437/10000000),(8363002/10000000),(7868178/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (86589/50000) (98633/50000) .defect [⟨(3982647/10000000),(15322114/10000000),(12999324/10000000)⟩,⟨(2514342/10000000),(8248584/10000000),(8056867/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (86589/50000) (98633/50000) .defect [⟨(3962552/10000000),(15194166/10000000),(13210927/10000000)⟩,⟨(2514199/10000000),(8130431/10000000),(8172497/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (86589/50000) (98633/50000) .defect [⟨(3941289/10000000),(15059816/10000000),(13412659/10000000)⟩,⟨(2545419/10000000),(8010541/10000000),(8283803/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (86589/50000) (98633/50000) .defect [⟨(3918970/10000000),(14919200/10000000),(13604253/10000000)⟩,⟨(2573886/10000000),(7889101/10000000),(8366192/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (86589/50000) (98633/50000) .defect [⟨(3895714/10000000),(14772466/10000000),(13785471/10000000)⟩,⟨(2591789/10000000),(7766294/10000000),(8375526/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (86589/50000) (98633/50000) .defect [⟨(3888231/10000000),(14642631/10000000),(13979415/10000000)⟩,⟨(2608974/10000000),(7644017/10000000),(8381362/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (86589/50000) (98633/50000) .geometry [⟨(3863475/10000000),(14484211/10000000),(14139113/10000000)⟩,⟨(2624453/10000000),(7519013/10000000),(8376756/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (86589/50000) (98633/50000) .geometry [⟨(3838165/10000000),(14320165/10000000),(14208308/10000000)⟩,⟨(2623596/10000000),(7393199/10000000),(8264663/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band03.val.rho (Fifteen.Seed.band03.val.signs[19]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band03.val.rho (Fifteen.Seed.band03.val.signs[19]'(by decide)).beta (Fifteen.Seed.band03.val.signs[19]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band03.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band115
