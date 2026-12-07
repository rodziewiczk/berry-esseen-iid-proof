module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band005
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨1,99361/96000⟩, ⟨-16691501629/160000000000,-1517409239/16000000000⟩, (RationalRange.mk (-6851092979/30000000000) (-5072616427/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (182813/100000) (149089/100000) .defect [⟨(3157722/10000000),(12233133/10000000),(14653126/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (182813/100000) (149089/100000) .defect [⟨(3159480/10000000),(12223326/10000000),(14657406/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (182813/100000) (149089/100000) .defect [⟨(3161123/10000000),(12198715/10000000),(14660985/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (182813/100000) (149089/100000) .defect [⟨(3162650/10000000),(12135237/10000000),(14663867/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (182813/100000) (149089/100000) .defect [⟨(3164058/10000000),(12071784/10000000),(14666052/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (182813/100000) (149089/100000) .defect [⟨(3165347/10000000),(12008360/10000000),(14667545/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (182813/100000) (149089/100000) .defect [⟨(3166515/10000000),(11944965/10000000),(14668348/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (182813/100000) (149089/100000) .defect [⟨(3167563/10000000),(11881602/10000000),(14668462/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (182813/100000) (149089/100000) .defect [⟨(3168487/10000000),(11818272/10000000),(14667891/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (182813/100000) (149089/100000) .defect [⟨(3169289/10000000),(11754979/10000000),(14666637/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (182813/100000) (149089/100000) .defect [⟨(3169966/10000000),(11691724/10000000),(14664703/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (182813/100000) (149089/100000) .defect [⟨(3170518/10000000),(11628637/10000000),(14662091/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (182813/100000) (149089/100000) .defect [⟨(3162704/10000000),(11568365/10000000),(14613682/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (182813/100000) (149089/100000) .defect [⟨(3151681/10000000),(11508122/10000000),(14547695/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[5]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band00.val.rho (Fifteen.Seed.band00.val.signs[5]'(by decide)).beta (Fifteen.Seed.band00.val.signs[5]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band00.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band005
