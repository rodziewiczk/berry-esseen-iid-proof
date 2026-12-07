module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band462
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨-268065747/4000000000,-268065747/8000000000⟩, (RationalRange.mk (-3263683047/5000000000) (2282084267/5000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (255079/100000) (255079/100000) .defect [⟨(11022183/10000000),(22187313/10000000),(25535496/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (255079/100000) (255079/100000) .defect [⟨(11439123/10000000),(22261911/10000000),(25989326/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (255079/100000) (255079/100000) .defect [⟨(11798314/10000000),(21593937/10000000),(26309680/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (255079/100000) (255079/100000) .defect [⟨(12111850/10000000),(20901249/10000000),(26517537/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (255079/100000) (255079/100000) .defect [⟨(12387157/10000000),(20196729/10000000),(26628010/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (255079/100000) (255079/100000) .defect [⟨(12576988/10000000),(19448591/10000000),(26617324/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (255079/100000) (255079/100000) .defect [⟨(12716251/10000000),(18689416/10000000),(26517914/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (255079/100000) (255079/100000) .defect [⟨(12803645/10000000),(17921941/10000000),(26335509/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (255079/100000) (255079/100000) .defect [⟨(12861783/10000000),(17195395/10000000),(26092511/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (255079/100000) (255079/100000) .defect [⟨(12992274/10000000),(16700179/10000000),(26229153/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (255079/100000) (255079/100000) .defect [⟨(13073484/10000000),(16210759/10000000),(26399795/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (255079/100000) (255079/100000) .defect [⟨(13140106/10000000),(15714028/10000000),(26509713/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (255079/100000) (255079/100000) .defect [⟨(13119822/10000000),(15158175/10000000),(26512991/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (255079/100000) (255079/100000) .defect [⟨(12535888/10000000),(14575117/10000000),(25563783/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[14]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[14]'(by decide)).beta (Fifteen.Seed.band14.val.signs[14]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band462
