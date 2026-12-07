module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band195
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨19361/16000,119527/96000⟩, ⟨-6267247363/20000000000,-1446287853/5000000000⟩, (RationalRange.mk (-22457878037/30000000000) (-14740248751/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (77/32) (69727/50000) .defect [⟨(11918890/10000000),(17047740/10000000),(33055193/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (77/32) (69727/50000) .defect [⟨(11876440/10000000),(16853345/10000000),(32811256/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (77/32) (69727/50000) .defect [⟨(11829783/10000000),(16597961/10000000),(32559737/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (77/32) (69727/50000) .defect [⟨(11778351/10000000),(16343126/10000000),(32300313/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (77/32) (69727/50000) .defect [⟨(11742467/10000000),(16115230/10000000),(32050951/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (77/32) (69727/50000) .defect [⟨(11673456/10000000),(15862611/10000000),(31769159/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (77/32) (69727/50000) .defect [⟨(11609711/10000000),(15620830/10000000),(31488726/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (77/32) (69727/50000) .defect [⟨(11528265/10000000),(15365755/10000000),(31189740/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (77/32) (69727/50000) .defect [⟨(11455875/10000000),(15125372/10000000),(30895655/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (77/32) (69727/50000) .defect [⟨(11379338/10000000),(14885788/10000000),(30595071/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (77/32) (69727/50000) .defect [⟨(11286655/10000000),(14634507/10000000),(30277675/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (77/32) (69727/50000) .defect [⟨(11202195/10000000),(14396797/10000000),(29964751/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (77/32) (69727/50000) .defect [⟨(11036593/10000000),(14148828/10000000),(29476879/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (77/32) (69727/50000) .defect [⟨(10792865/10000000),(13913300/10000000),(28782228/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[3]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[3]'(by decide)).beta (Fifteen.Seed.band06.val.signs[3]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band06.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band195
