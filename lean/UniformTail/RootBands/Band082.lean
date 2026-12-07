module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band082
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨51361/48000,35361/32000⟩, ⟨2592989997/80000000000,7778969991/160000000000⟩, (RationalRange.mk (-3087649/80000000) (1988329569/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (86589/50000) (187631/100000) .defect [⟨(3251641/10000000),(14661543/10000000),(11036799/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (86589/50000) (187631/100000) .defect [⟨(3234356/10000000),(14555566/10000000),(11133210/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (86589/50000) (187631/100000) .defect [⟨(3197864/10000000),(14348974/10000000),(11231601/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (86589/50000) (187631/100000) .defect [⟨(3205351/10000000),(14265135/10000000),(11432649/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (86589/50000) (187631/100000) .defect [⟨(3192380/10000000),(14167681/10000000),(11609953/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (86589/50000) (187631/100000) .defect [⟨(3178669/10000000),(14065980/10000000),(11781412/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (86589/50000) (187631/100000) .defect [⟨(3164273/10000000),(13960107/10000000),(11948734/10000000)⟩,⟨(1923228/10000000),(7323237/10000000),(7236314/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (86589/50000) (187631/100000) .defect [⟨(3149246/10000000),(13850138/10000000),(12115164/10000000)⟩,⟨(1932231/10000000),(7229340/10000000),(7332109/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (86589/50000) (187631/100000) .defect [⟨(3133646/10000000),(13736155/10000000),(12274991/10000000)⟩,⟨(1955805/10000000),(7134583/10000000),(7425103/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (86589/50000) (187631/100000) .defect [⟨(3117533/10000000),(13618242/10000000),(12428071/10000000)⟩,⟨(1975411/10000000),(7039068/10000000),(7483102/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (86589/50000) (187631/100000) .defect [⟨(3116688/10000000),(13521090/10000000),(12599652/10000000)⟩,⟨(1990517/10000000),(6944495/10000000),(7505324/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (86589/50000) (187631/100000) .defect [⟨(3099736/10000000),(13395660/10000000),(12738709/10000000)⟩,⟨(2004653/10000000),(6847747/10000000),(7520240/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (86589/50000) (187631/100000) .defect [⟨(3066744/10000000),(13241827/10000000),(12845587/10000000)⟩,⟨(2017767/10000000),(6748985/10000000),(7527687/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (86589/50000) (187631/100000) .geometry [⟨(3049216/10000000),(13109117/10000000),(12889991/10000000)⟩,⟨(2021193/10000000),(6651445/10000000),(7463014/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band02.val.rho (Fifteen.Seed.band02.val.signs[18]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band02.val.rho (Fifteen.Seed.band02.val.signs[18]'(by decide)).beta (Fifteen.Seed.band02.val.signs[18]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band02.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band082
