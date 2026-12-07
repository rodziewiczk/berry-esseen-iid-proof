module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band437
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨139693/96000,71527/48000⟩, ⟨5212473863/32000000000,15637421589/80000000000⟩, (RationalRange.mk (-1792912733/15000000000) (1556516887/1875000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (211719/100000) (288803/100000) .defect [⟨(11338241/10000000),(22470119/10000000),(17079837/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (211719/100000) (288803/100000) .defect [⟨(11645695/10000000),(22734480/10000000),(17768273/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (211719/100000) (288803/100000) .defect [⟨(11704826/10000000),(22471957/10000000),(18499990/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (211719/100000) (288803/100000) .defect [⟨(11837116/10000000),(22498589/10000000),(19458360/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (211719/100000) (288803/100000) .defect [⟨(11920048/10000000),(22465241/10000000),(20354449/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (211719/100000) (288803/100000) .defect [⟨(11955717/10000000),(22373714/10000000),(21185514/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (211719/100000) (288803/100000) .defect [⟨(12002697/10000000),(22264117/10000000),(21987886/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (211719/100000) (288803/100000) .defect [⟨(12182997/10000000),(22097197/10000000),(22717274/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (211719/100000) (288803/100000) .defect [⟨(12560117/10000000),(21893754/10000000),(23390943/10000000)⟩,⟨(9023453/10000000),(12611728/10000000),(15305045/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (211719/100000) (288803/100000) .defect [⟨(12920261/10000000),(21654830/10000000),(24006337/10000000)⟩,⟨(9287895/10000000),(12365811/10000000),(15755933/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (211719/100000) (288803/100000) .defect [⟨(13252240/10000000),(21376885/10000000),(24556919/10000000)⟩,⟨(9530730/10000000),(12103602/10000000),(16132112/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (211719/100000) (288803/100000) .defect [⟨(13533795/10000000),(21048501/10000000),(25029381/10000000)⟩,⟨(9560359/10000000),(11825135/10000000),(16042357/10000000)⟩,⟨(8945711/10000000),(11108469/10000000),(14386915/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (211719/100000) (288803/100000) .defect [⟨(13779022/10000000),(20682873/10000000),(25433766/10000000)⟩,⟨(9520250/10000000),(11532812/10000000),(15804436/10000000)⟩,⟨(8840023/10000000),(10769391/10000000),(13982542/10000000)⟩,⟨(8761477/10000000),(10661222/10000000),(13747846/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (211719/100000) (288803/100000) .geometry [⟨(14000196/10000000),(20291893/10000000),(25778458/10000000)⟩,⟨(9170978/10000000),(11209227/10000000),(14928515/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[21]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[21]'(by decide)).beta (Fifteen.Seed.band13.val.signs[21]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band13.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band437
