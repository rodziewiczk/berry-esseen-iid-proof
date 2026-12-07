module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band337
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨12961/9600,132971/96000⟩, ⟨2355043333/80000000000,2355043333/40000000000⟩, (RationalRange.mk (-4873686263/15000000000) (14935837123/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (216537/100000) (77/32) .defect [⟨(7370118/10000000),(20068996/10000000),(17968758/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (216537/100000) (77/32) .defect [⟨(7414949/10000000),(19895030/10000000),(18462494/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (216537/100000) (77/32) .defect [⟨(7328780/10000000),(19398462/10000000),(18865571/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (216537/100000) (77/32) .defect [⟨(7309280/10000000),(18910155/10000000),(19224504/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (216537/100000) (77/32) .defect [⟨(7482737/10000000),(18388440/10000000),(19497198/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (216537/100000) (77/32) .defect [⟨(7638372/10000000),(17862580/10000000),(19705624/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (216537/100000) (77/32) .defect [⟨(7867406/10000000),(17527440/10000000),(20078006/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (216537/100000) (77/32) .defect [⟨(8078464/10000000),(17281337/10000000),(20552849/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (216537/100000) (77/32) .defect [⟨(8297801/10000000),(17028580/10000000),(20996054/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (216537/100000) (77/32) .defect [⟨(8471371/10000000),(16722144/10000000),(21362367/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (216537/100000) (77/32) .defect [⟨(8623129/10000000),(16387445/10000000),(21672961/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (216537/100000) (77/32) .defect [⟨(8751486/10000000),(16026001/10000000),(21927087/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (216537/100000) (77/32) .geometry [⟨(8829308/10000000),(15619113/10000000),(22103055/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (216537/100000) (77/32) .geometry [⟨(8831455/10000000),(15196535/10000000),(22112719/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[17]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[17]'(by decide)).beta (Fifteen.Seed.band10.val.signs[17]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band10.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band337
