module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band100
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨35361/32000,27361/24000⟩, ⟨-2230590093/10000000000,-8178830341/40000000000⟩, (RationalRange.mk (-15624078017/30000000000) (-5130302201/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (216537/100000) (144271/100000) .defect [⟨(7219116/10000000),(15113415/10000000),(24567371/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (216537/100000) (144271/100000) .defect [⟨(7205161/10000000),(14998084/10000000),(24478229/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (216537/100000) (144271/100000) .defect [⟨(7205718/10000000),(14823368/10000000),(24402487/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (216537/100000) (144271/100000) .defect [⟨(7180422/10000000),(14616721/10000000),(24294403/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (216537/100000) (144271/100000) .defect [⟨(7177142/10000000),(14442703/10000000),(24208316/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (216537/100000) (144271/100000) .defect [⟨(7171955/10000000),(14269054/10000000),(24117161/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (216537/100000) (144271/100000) .defect [⟨(7148725/10000000),(14079129/10000000),(24002909/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (216537/100000) (144271/100000) .defect [⟨(7139758/10000000),(13913407/10000000),(23901963/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (216537/100000) (144271/100000) .defect [⟨(7106267/10000000),(13718941/10000000),(23770903/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (216537/100000) (144271/100000) .defect [⟨(7093579/10000000),(13553991/10000000),(23660561/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (216537/100000) (144271/100000) .defect [⟨(7063196/10000000),(13369123/10000000),(23527947/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (216537/100000) (144271/100000) .defect [⟨(7046862/10000000),(13205060/10000000),(23408559/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (216537/100000) (144271/100000) .defect [⟨(7002090/10000000),(13021371/10000000),(23232421/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (216537/100000) (144271/100000) .defect [⟨(6912017/10000000),(12858327/10000000),(22879047/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band03.val.rho (Fifteen.Seed.band03.val.signs[4]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band03.val.rho (Fifteen.Seed.band03.val.signs[4]'(by decide)).beta (Fifteen.Seed.band03.val.signs[4]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band03.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band100
