module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band227
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨119527/96000,15361/12000⟩, ⟨-53248312403/160000000000,-12288072093/40000000000⟩, (RationalRange.mk (-24240630289/30000000000) (-15465622253/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (250261/100000) (144271/100000) .defect [⟨(13444029/10000000),(17705719/10000000),(35326167/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (250261/100000) (144271/100000) .defect [⟨(13391358/10000000),(17468252/10000000),(35025281/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (250261/100000) (144271/100000) .defect [⟨(13331618/10000000),(17183227/10000000),(34714776/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (250261/100000) (144271/100000) .defect [⟨(13266570/10000000),(16899649/10000000),(34396319/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (250261/100000) (144271/100000) .defect [⟨(13195540/10000000),(16622833/10000000),(34069551/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (250261/100000) (144271/100000) .defect [⟨(13117947/10000000),(16350554/10000000),(33734183/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (250261/100000) (144271/100000) .defect [⟨(13035401/10000000),(16079659/10000000),(33391702/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (250261/100000) (144271/100000) .defect [⟨(12946685/10000000),(15808886/10000000),(33041270/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (250261/100000) (144271/100000) .defect [⟨(12853272/10000000),(15539638/10000000),(32684233/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (250261/100000) (144271/100000) .defect [⟨(12754684/10000000),(15271379/10000000),(32320332/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (250261/100000) (144271/100000) .defect [⟨(12642960/10000000),(14996249/10000000),(31943223/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (250261/100000) (144271/100000) .defect [⟨(12536177/10000000),(14731885/10000000),(31567703/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (250261/100000) (144271/100000) .defect [⟨(12303754/10000000),(14438230/10000000),(30960957/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (250261/100000) (144271/100000) .defect [⟨(11996853/10000000),(14176829/10000000),(30140132/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[3]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[3]'(by decide)).beta (Fifteen.Seed.band07.val.signs[3]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band07.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band227
