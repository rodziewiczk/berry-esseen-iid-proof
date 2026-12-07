module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band256
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨15361/12000,42083/32000⟩, ⟨-4316144809/10000000000,-12948434427/32000000000⟩, (RationalRange.mk (-1196193593/1250000000) (-8424347499/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (67383/25000) (64909/50000) .defect [⟨(17143326/10000000),(16613020/10000000),(41452204/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (67383/25000) (64909/50000) .defect [⟨(17083617/10000000),(16565095/10000000),(41253114/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (67383/25000) (64909/50000) .defect [⟨(17044267/10000000),(16518655/10000000),(41069124/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (67383/25000) (64909/50000) .defect [⟨(16982604/10000000),(16404315/10000000),(40868244/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (67383/25000) (64909/50000) .defect [⟨(16941155/10000000),(16309687/10000000),(40682346/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (67383/25000) (64909/50000) .defect [⟨(16876867/10000000),(16195042/10000000),(40479198/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (67383/25000) (64909/50000) .defect [⟨(16833377/10000000),(16100553/10000000),(40291461/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (67383/25000) (64909/50000) .defect [⟨(16767980/10000000),(15986970/10000000),(40087200/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (67383/25000) (64909/50000) .defect [⟨(16722510/10000000),(15892646/10000000),(39897692/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (67383/25000) (64909/50000) .defect [⟨(16654682/10000000),(15778887/10000000),(39691350/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (67383/25000) (64909/50000) .defect [⟨(16585265/10000000),(15666037/10000000),(39481867/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (67383/25000) (64909/50000) .defect [⟨(16447125/10000000),(15572043/10000000),(39109866/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (67383/25000) (64909/50000) .defect [⟨(16287245/10000000),(15459651/10000000),(38719752/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (67383/25000) (64909/50000) .defect [⟨(16146265/10000000),(15365896/10000000),(38341662/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[0]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[0]'(by decide)).beta (Fifteen.Seed.band08.val.signs[0]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band08.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band256
