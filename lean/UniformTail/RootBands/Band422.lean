module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band422
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨139693/96000,71527/48000⟩, ⟨-5212473863/16000000000,-46912264767/160000000000⟩, (RationalRange.mk (-30280285669/30000000000) (-7773092723/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (56797/20000) (6014/3125) .defect [⟨(20432943/10000000),(22936918/10000000),(41884534/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (56797/20000) (6014/3125) .defect [⟨(20358088/10000000),(22279990/10000000),(41241707/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (56797/20000) (6014/3125) .defect [⟨(20283828/10000000),(21648752/10000000),(40588628/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (56797/20000) (6014/3125) .defect [⟨(20137849/10000000),(20985451/10000000),(39882241/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (56797/20000) (6014/3125) .defect [⟨(19958299/10000000),(20321098/10000000),(39147770/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (56797/20000) (6014/3125) .defect [⟨(19746587/10000000),(19656923/10000000),(38387320/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (56797/20000) (6014/3125) .defect [⟨(19475521/10000000),(18978077/10000000),(37585598/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (56797/20000) (6014/3125) .defect [⟨(19204623/10000000),(18339265/10000000),(36779296/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (56797/20000) (6014/3125) .defect [⟨(18878805/10000000),(17682478/10000000),(35936016/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (56797/20000) (6014/3125) .defect [⟨(18528622/10000000),(17030518/10000000),(35074615/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (56797/20000) (6014/3125) .defect [⟨(18155989/10000000),(16384510/10000000),(34196615/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (56797/20000) (6014/3125) .defect [⟨(17762897/10000000),(15745568/10000000),(33303478/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (56797/20000) (6014/3125) .defect [⟨(17176558/10000000),(15113257/10000000),(32117144/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (56797/20000) (6014/3125) .defect [⟨(16174332/10000000),(14474074/10000000),(30261962/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[6]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[6]'(by decide)).beta (Fifteen.Seed.band13.val.signs[6]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band13.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band422
