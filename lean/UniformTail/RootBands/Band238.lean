module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band238
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨119527/96000,15361/12000⟩, ⟨-4096024031/80000000000,-4096024031/160000000000⟩, (RationalRange.mk (-11360405611/30000000000) (427280287/1875000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (211719/100000) (103451/50000) .defect [⟨(5593006/10000000),(17764326/10000000),(18530829/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (211719/100000) (103451/50000) .defect [⟨(5694788/10000000),(17602980/10000000),(18758621/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (211719/100000) (103451/50000) .defect [⟨(5810034/10000000),(17163761/10000000),(18965944/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (211719/100000) (103451/50000) .defect [⟨(5893815/10000000),(16692565/10000000),(19104633/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (211719/100000) (103451/50000) .defect [⟨(5989655/10000000),(16242702/10000000),(19225495/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (211719/100000) (103451/50000) .defect [⟨(6050877/10000000),(15761336/10000000),(19279955/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (211719/100000) (103451/50000) .defect [⟨(6099624/10000000),(15276129/10000000),(19294521/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (211719/100000) (103451/50000) .defect [⟨(6135340/10000000),(14787911/10000000),(19270589/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (211719/100000) (103451/50000) .defect [⟨(6134791/10000000),(14274450/10000000),(19186099/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (211719/100000) (103451/50000) .defect [⟨(6194893/10000000),(13900542/10000000),(19205084/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (211719/100000) (103451/50000) .defect [⟨(6260142/10000000),(13618181/10000000),(19380836/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (211719/100000) (103451/50000) .defect [⟨(6334205/10000000),(13345754/10000000),(19541832/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (211719/100000) (103451/50000) .defect [⟨(6372443/10000000),(13033486/10000000),(19643157/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (211719/100000) (103451/50000) .defect [⟨(6292443/10000000),(12709301/10000000),(19419134/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[14]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[14]'(by decide)).beta (Fifteen.Seed.band07.val.signs[14]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band07.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band238
