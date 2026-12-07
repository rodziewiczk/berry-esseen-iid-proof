module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band309
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨42083/32000,12961/9600⟩, ⟨2260041349/16000000000,6780124047/40000000000⟩, (RationalRange.mk (-516832069/15000000000) (780302357/1200000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (6014/3125) (255079/100000) .defect [⟨(8401216/10000000),(20435999/10000000),(14833957/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (6014/3125) (255079/100000) .defect [⟨(8594798/10000000),(20671677/10000000),(15370553/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (6014/3125) (255079/100000) .defect [⟨(8643848/10000000),(20647255/10000000),(16020618/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (6014/3125) (255079/100000) .defect [⟨(8705978/10000000),(20617345/10000000),(16682667/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (6014/3125) (255079/100000) .defect [⟨(8711901/10000000),(20523626/10000000),(17285906/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (6014/3125) (255079/100000) .defect [⟨(8731754/10000000),(20425233/10000000),(17882536/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (6014/3125) (255079/100000) .defect [⟨(8741197/10000000),(20301681/10000000),(18447565/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (6014/3125) (255079/100000) .defect [⟨(8719432/10000000),(20135494/10000000),(18960623/10000000)⟩,⟨(6057125/10000000),(11441966/10000000),(12184619/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (6014/3125) (255079/100000) .defect [⟨(8687778/10000000),(19944540/10000000),(19438350/10000000)⟩,⟨(6184160/10000000),(11203820/10000000),(12465938/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (6014/3125) (255079/100000) .defect [⟨(8651819/10000000),(19732380/10000000),(19882270/10000000)⟩,⟨(6295260/10000000),(10963740/10000000),(12677444/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (6014/3125) (255079/100000) .defect [⟨(8829975/10000000),(19496508/10000000),(20287943/10000000)⟩,⟨(6389396/10000000),(10752960/10000000),(12837973/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (6014/3125) (255079/100000) .defect [⟨(8997645/10000000),(19239210/10000000),(20655880/10000000)⟩,⟨(6413957/10000000),(10534523/10000000),(12780156/10000000)⟩,⟨(6190409/10000000),(10079888/10000000),(11892783/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (6014/3125) (255079/100000) .live [⟨(9155453/10000000),(18963057/10000000),(20986896/10000000)⟩,⟨(6429590/10000000),(10309706/10000000),(12695066/10000000)⟩,⟨(6176943/10000000),(9833838/10000000),(11702685/10000000)⟩,⟨(6158628/10000000),(9792013/10000000),(11623152/10000000)⟩,⟨(6157322/10000000),(9788897/10000000),(11617368/10000000)⟩,⟨(6157229/10000000),(9788672/10000000),(11616954/10000000)⟩,⟨(6157222/10000000),(9788656/10000000),(11616924/10000000)⟩,⟨(6157222/10000000),(9788655/10000000),(11616922/10000000)⟩] (.live ⟨⟨68038769833847492551/166043540585000000000,98004770751152507449/227314594722500000000⟩,⟨33208708117/39598943572,90925837889/79197887144⟩,⟨(6157222/10000000),(9788655/10000000),(11616922/10000000)⟩⟩))
  | ⟨13, _⟩ => (RootProjection.mk (6014/3125) (255079/100000) .geometry [⟨(9272428/10000000),(18643485/10000000),(21256134/10000000)⟩,⟨(6332685/10000000),(10074886/10000000),(12246917/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[21]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[21]'(by decide)).beta (Fifteen.Seed.band09.val.signs[21]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band09.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band309
