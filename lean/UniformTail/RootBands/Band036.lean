module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band036
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨99361/96000,51361/48000⟩, ⟨-3197210961/20000000000,-11723106857/80000000000⟩, (RationalRange.mk (-665608069/1875000000) (-1941570143/7500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4658916/10000000),(13343444/10000000),(18795152/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4661707/10000000),(13324374/10000000),(18782921/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4664066/10000000),(13239591/10000000),(18768888/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4665989/10000000),(13140380/10000000),(18753068/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4652697/10000000),(13017699/10000000),(18714662/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4653743/10000000),(12918731/10000000),(18695353/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4654347/10000000),(12819892/10000000),(18674301/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4654510/10000000),(12721188/10000000),(18651521/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4654228/10000000),(12626248/10000000),(18627028/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4653502/10000000),(12532121/10000000),(18600838/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4634239/10000000),(12410490/10000000),(18547717/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4632622/10000000),(12316607/10000000),(18518219/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4621184/10000000),(12222852/10000000),(18447295/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (98633/50000) (144271/100000) .defect [⟨(4592706/10000000),(12129231/10000000),(18304074/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band01.val.rho (Fifteen.Seed.band01.val.signs[4]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band01.val.rho (Fifteen.Seed.band01.val.signs[4]'(by decide)).beta (Fifteen.Seed.band01.val.signs[4]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band01.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band036
