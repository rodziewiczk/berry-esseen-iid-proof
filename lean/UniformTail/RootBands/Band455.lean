module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band455
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨-2412591723/8000000000,-268065747/1000000000⟩, (RationalRange.mk (-2027075587/2000000000) (-287843413/2000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (288803/100000) (103451/50000) .defect [⟨(20886669/10000000),(23998932/10000000),(41559430/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (288803/100000) (103451/50000) .defect [⟨(20908410/10000000),(23289402/10000000),(40971972/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (288803/100000) (103451/50000) .defect [⟨(20873861/10000000),(22566264/10000000),(40333319/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (288803/100000) (103451/50000) .defect [⟨(20768195/10000000),(21819345/10000000),(39637899/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (288803/100000) (103451/50000) .defect [⟨(20610713/10000000),(21064297/10000000),(38899908/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (288803/100000) (103451/50000) .defect [⟨(20411480/10000000),(20309190/10000000),(38127329/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (288803/100000) (103451/50000) .defect [⟨(20141112/10000000),(19532322/10000000),(37304916/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (288803/100000) (103451/50000) .defect [⟨(19863465/10000000),(18801013/10000000),(36470931/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (288803/100000) (103451/50000) .defect [⟨(19520182/10000000),(18055646/10000000),(35592898/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (288803/100000) (103451/50000) .defect [⟨(19144356/10000000),(17315940/10000000),(34690697/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (288803/100000) (103451/50000) .defect [⟨(18734562/10000000),(16580632/10000000),(33764150/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (288803/100000) (103451/50000) .defect [⟨(18274424/10000000),(15837876/10000000),(32804337/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (288803/100000) (103451/50000) .defect [⟨(17689338/10000000),(15104569/10000000),(31673971/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (288803/100000) (103451/50000) .defect [⟨(16578091/10000000),(14386560/10000000),(29715562/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[7]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[7]'(by decide)).beta (Fifteen.Seed.band14.val.signs[7]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band455
