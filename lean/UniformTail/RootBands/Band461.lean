module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band461
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨-804197241/8000000000,-268065747/4000000000⟩, (RationalRange.mk (-7119812711/10000000000) (1920334291/5000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (32487/12500) (250261/100000) .defect [⟨(12382992/10000000),(22931935/10000000),(27909265/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (32487/12500) (250261/100000) .defect [⟨(12811472/10000000),(22647268/10000000),(28263106/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (32487/12500) (250261/100000) .defect [⟨(13162118/10000000),(21956391/10000000),(28477803/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (32487/12500) (250261/100000) .defect [⟨(13435625/10000000),(21222528/10000000),(28566502/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (32487/12500) (250261/100000) .defect [⟨(13698057/10000000),(20503932/10000000),(28584046/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (32487/12500) (250261/100000) .defect [⟨(13870043/10000000),(19742977/10000000),(28484921/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (32487/12500) (250261/100000) .defect [⟨(13988513/10000000),(18972751/10000000),(28301470/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (32487/12500) (250261/100000) .defect [⟨(14014439/10000000),(18166226/10000000),(28015161/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (32487/12500) (250261/100000) .defect [⟨(14024873/10000000),(17401142/10000000),(27680412/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (32487/12500) (250261/100000) .defect [⟨(13986125/10000000),(16661031/10000000),(27283015/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (32487/12500) (250261/100000) .defect [⟨(14035224/10000000),(16149841/10000000),(27362136/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (32487/12500) (250261/100000) .defect [⟨(14046857/10000000),(15629986/10000000),(27416218/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (32487/12500) (250261/100000) .defect [⟨(14012880/10000000),(15084903/10000000),(27392572/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (32487/12500) (250261/100000) .geometry [⟨(13662953/10000000),(14510075/10000000),(26863393/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[13]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[13]'(by decide)).beta (Fifteen.Seed.band14.val.signs[13]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band461
