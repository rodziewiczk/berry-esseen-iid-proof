module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band244
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨119527/96000,15361/12000⟩, ⟨4096024031/40000000000,4096024031/32000000000⟩, (RationalRange.mk (-1751220547/30000000000) (15401817307/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (187631/100000) (23099/10000) .defect [⟨(6703917/10000000),(19074103/10000000),(14078940/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (187631/100000) (23099/10000) .defect [⟨(6757587/10000000),(19059261/10000000),(14407930/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (187631/100000) (23099/10000) .defect [⟨(6782737/10000000),(18916552/10000000),(14873858/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (187631/100000) (23099/10000) .defect [⟨(6789728/10000000),(18831923/10000000),(15374875/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (187631/100000) (23099/10000) .defect [⟨(6790057/10000000),(18727956/10000000),(15860099/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (187631/100000) (23099/10000) .defect [⟨(6784886/10000000),(18605787/10000000),(16322623/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (187631/100000) (23099/10000) .defect [⟨(6772975/10000000),(18464187/10000000),(16759282/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (187631/100000) (23099/10000) .defect [⟨(6756489/10000000),(18305260/10000000),(17170576/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (187631/100000) (23099/10000) .defect [⟨(6734075/10000000),(18127651/10000000),(17553536/10000000)⟩,⟨(4620622/10000000),(9986378/10000000),(10863483/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (187631/100000) (23099/10000) .defect [⟨(6684853/10000000),(17910704/10000000),(17886091/10000000)⟩,⟨(4694362/10000000),(9771897/10000000),(11025517/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (187631/100000) (23099/10000) .defect [⟨(6775860/10000000),(17698782/10000000),(18211576/10000000)⟩,⟨(4731487/10000000),(9579554/10000000),(11043897/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (187631/100000) (23099/10000) .defect [⟨(6875638/10000000),(17448270/10000000),(18485357/10000000)⟩,⟨(4754002/10000000),(9383335/10000000),(11005153/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (187631/100000) (23099/10000) .defect [⟨(6967129/10000000),(17181795/10000000),(18728860/10000000)⟩,⟨(4770534/10000000),(9182315/10000000),(10944475/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (187631/100000) (23099/10000) .geometry [⟨(7035338/10000000),(16900003/10000000),(18897670/10000000)⟩,⟨(4747788/10000000),(8974640/10000000),(10722075/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[20]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[20]'(by decide)).beta (Fifteen.Seed.band07.val.signs[20]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band07.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band244
