module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band450
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨-1876460229/4000000000,-3484854711/8000000000⟩, (RationalRange.mk (-12060225211/10000000000) (-477786537/625000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (308073/100000) (39681/25000) .defect [⟨(27146360/10000000),(21209264/10000000),(50988035/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (308073/100000) (39681/25000) .defect [⟨(26874023/10000000),(20800834/10000000),(50189574/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (308073/100000) (39681/25000) .defect [⟨(26595136/10000000),(20400902/10000000),(49392244/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (308073/100000) (39681/25000) .defect [⟨(26299104/10000000),(20006320/10000000),(48589990/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (308073/100000) (39681/25000) .defect [⟨(25992309/10000000),(19612085/10000000),(47786275/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (308073/100000) (39681/25000) .defect [⟨(25675314/10000000),(19218490/10000000),(46981290/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (308073/100000) (39681/25000) .defect [⟨(25320592/10000000),(18805770/10000000),(46159543/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (308073/100000) (39681/25000) .defect [⟨(24985592/10000000),(18414902/10000000),(45352951/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (308073/100000) (39681/25000) .defect [⟨(24642316/10000000),(18025641/10000000),(44545739/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (308073/100000) (39681/25000) .defect [⟨(24264527/10000000),(17619441/10000000),(43723108/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (308073/100000) (39681/25000) .defect [⟨(23906595/10000000),(17234384/10000000),(42915257/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (308073/100000) (39681/25000) .defect [⟨(23516369/10000000),(16833828/10000000),(42092879/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (308073/100000) (39681/25000) .defect [⟨(22599692/10000000),(16436727/10000000),(40489187/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (308073/100000) (39681/25000) .defect [⟨(21641913/10000000),(16043320/10000000),(38797167/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[2]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[2]'(by decide)).beta (Fifteen.Seed.band14.val.signs[2]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band450
