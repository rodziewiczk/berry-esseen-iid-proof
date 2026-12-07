module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band266
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨15361/12000,42083/32000⟩, ⟨-12948434427/80000000000,-4316144809/32000000000⟩, (RationalRange.mk (-6032210189/10000000000) (152643793/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (7369/3125) (187631/100000) .defect [⟨(9337597/10000000),(19545398/10000000),(26278703/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (7369/3125) (187631/100000) .defect [⟨(9425606/10000000),(19057954/10000000),(26243517/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (7369/3125) (187631/100000) .defect [⟨(9471847/10000000),(18522379/10000000),(26141857/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (7369/3125) (187631/100000) .defect [⟨(9523092/10000000),(18008387/10000000),(26018774/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (7369/3125) (187631/100000) .defect [⟨(9530801/10000000),(17466087/10000000),(25833030/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (7369/3125) (187631/100000) .defect [⟨(9521120/10000000),(16923833/10000000),(25610208/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (7369/3125) (187631/100000) .defect [⟨(9492835/10000000),(16381069/10000000),(25351054/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (7369/3125) (187631/100000) .defect [⟨(9445019/10000000),(15837397/10000000),(25056415/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (7369/3125) (187631/100000) .defect [⟨(9380355/10000000),(15313392/10000000),(24730077/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (7369/3125) (187631/100000) .defect [⟨(9297135/10000000),(14791454/10000000),(24371869/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (7369/3125) (187631/100000) .defect [⟨(9175871/10000000),(14250336/10000000),(23966361/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (7369/3125) (187631/100000) .defect [⟨(9059764/10000000),(13733547/10000000),(23551377/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (7369/3125) (187631/100000) .defect [⟨(8906692/10000000),(13198804/10000000),(23091900/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (7369/3125) (187631/100000) .defect [⟨(8554182/10000000),(12673297/10000000),(22168568/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[10]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[10]'(by decide)).beta (Fifteen.Seed.band08.val.signs[10]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band08.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band266
