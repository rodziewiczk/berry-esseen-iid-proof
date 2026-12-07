module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band162
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨22561/19200,19361/16000⟩, ⟨-12580244327/40000000000,-23363310893/80000000000⟩, (RationalRange.mk (-7150409797/10000000000) (-5354007221/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (7369/3125) (33659/25000) .defect [⟨(10997715/10000000),(16068282/10000000),(31910078/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (7369/3125) (33659/25000) .defect [⟨(10981762/10000000),(15989796/10000000),(31750227/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (7369/3125) (33659/25000) .defect [⟨(10933382/10000000),(15790704/10000000),(31558025/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (7369/3125) (33659/25000) .defect [⟨(10912479/10000000),(15631874/10000000),(31389290/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (7369/3125) (33659/25000) .defect [⟨(10871490/10000000),(15453665/10000000),(31199882/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (7369/3125) (33659/25000) .defect [⟨(10817325/10000000),(15263813/10000000),(30996333/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (7369/3125) (33659/25000) .defect [⟨(10789246/10000000),(15105658/10000000),(30815017/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (7369/3125) (33659/25000) .defect [⟨(10741503/10000000),(14928679/10000000),(30613679/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (7369/3125) (33659/25000) .defect [⟨(10708828/10000000),(14771083/10000000),(30424432/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (7369/3125) (33659/25000) .defect [⟨(10656723/10000000),(14594988/10000000),(30215535/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (7369/3125) (33659/25000) .defect [⟨(10592782/10000000),(14408782/10000000),(29994062/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (7369/3125) (33659/25000) .defect [⟨(10553523/10000000),(14252315/10000000),(29793639/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (7369/3125) (33659/25000) .defect [⟨(10434367/10000000),(14077888/10000000),(29418610/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (7369/3125) (33659/25000) .defect [⟨(10265148/10000000),(13894702/10000000),(28928803/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[2]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[2]'(by decide)).beta (Fifteen.Seed.band05.val.signs[2]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band05.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band162
