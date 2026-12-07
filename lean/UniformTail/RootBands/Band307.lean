module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band307
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨42083/32000,12961/9600⟩, ⟨6780124047/80000000000,2260041349/20000000000⟩, (RationalRange.mk (-5075081177/30000000000) (1046750477/1875000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (50521/25000) (245443/100000) .defect [⟨(7583246/10000000),(20026971/10000000),(15865161/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (50521/25000) (245443/100000) .defect [⟨(7662382/10000000),(19986655/10000000),(16335047/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (50521/25000) (245443/100000) .defect [⟨(7605957/10000000),(19576046/10000000),(16756925/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (50521/25000) (245443/100000) .defect [⟨(7564194/10000000),(19182512/10000000),(17148288/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (50521/25000) (245443/100000) .defect [⟨(7562138/10000000),(19003879/10000000),(17703297/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (50521/25000) (245443/100000) .defect [⟨(7580080/10000000),(18888066/10000000),(18305873/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (50521/25000) (245443/100000) .defect [⟨(7566314/10000000),(18725082/10000000),(18849902/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (50521/25000) (245443/100000) .defect [⟨(7772691/10000000),(18534231/10000000),(19352804/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (50521/25000) (245443/100000) .defect [⟨(7949832/10000000),(18295291/10000000),(19792833/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (50521/25000) (245443/100000) .defect [⟨(8141907/10000000),(18055442/10000000),(20213723/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (50521/25000) (245443/100000) .defect [⟨(8318827/10000000),(17789962/10000000),(20589323/10000000)⟩,⟨(5439229/10000000),(9683272/10000000),(12142028/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (50521/25000) (245443/100000) .defect [⟨(8455767/10000000),(17478486/10000000),(20899084/10000000)⟩,⟨(5451016/10000000),(9438495/10000000),(12048232/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (50521/25000) (245443/100000) .defect [⟨(8576285/10000000),(17144767/10000000),(21163792/10000000)⟩,⟨(5450618/10000000),(9186561/10000000),(11917514/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (50521/25000) (245443/100000) .defect [⟨(8663620/10000000),(16789979/10000000),(21344303/10000000)⟩,⟨(5419752/10000000),(8926071/10000000),(11685958/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[19]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[19]'(by decide)).beta (Fifteen.Seed.band09.val.signs[19]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band09.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band307
