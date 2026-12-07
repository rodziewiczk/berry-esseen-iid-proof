module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band320
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨12961/9600,132971/96000⟩, ⟨-2355043333/5000000000,-7065129999/16000000000⟩, (RationalRange.mk (-3203673541/3000000000) (-13965777349/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (56797/20000) (33659/25000) .defect [⟨(20739945/10000000),(17392682/10000000),(45703124/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (56797/20000) (33659/25000) .defect [⟨(20654121/10000000),(17338527/10000000),(45438527/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (56797/20000) (33659/25000) .defect [⟨(20568354/10000000),(17233917/10000000),(45174170/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (56797/20000) (33659/25000) .defect [⟨(20504402/10000000),(17125375/10000000),(44924702/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (56797/20000) (33659/25000) .defect [⟨(20416025/10000000),(16997445/10000000),(44658984/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (56797/20000) (33659/25000) .defect [⟨(20325309/10000000),(16868773/10000000),(44391895/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (56797/20000) (33659/25000) .defect [⟨(20257278/10000000),(16760283/10000000),(44140261/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (56797/20000) (33659/25000) .defect [⟨(20165261/10000000),(16632890/10000000),(43872699/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (56797/20000) (33659/25000) .defect [⟨(20071111/10000000),(16504905/10000000),(43603906/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (56797/20000) (33659/25000) .defect [⟨(19976913/10000000),(16378056/10000000),(43335282/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (56797/20000) (33659/25000) .defect [⟨(19903800/10000000),(16269823/10000000),(43081020/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (56797/20000) (33659/25000) .defect [⟨(19697011/10000000),(16143369/10000000),(42614840/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (56797/20000) (33659/25000) .defect [⟨(19470803/10000000),(16016469/10000000),(42114653/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (56797/20000) (33659/25000) .defect [⟨(19242865/10000000),(15890643/10000000),(41609571/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[0]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[0]'(by decide)).beta (Fifteen.Seed.band10.val.signs[0]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band10.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band320
