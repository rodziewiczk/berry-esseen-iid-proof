module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band416
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨139693/96000,71527/48000⟩, ⟨-5212473863/10000000000,-15637421589/32000000000⟩, (RationalRange.mk (-18323551091/15000000000) (-1259914871/1200000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (308073/100000) (149089/100000) .defect [⟨(26556499/10000000),(18531756/10000000),(51504957/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (308073/100000) (149089/100000) .defect [⟨(26422614/10000000),(18451132/10000000),(51137204/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (308073/100000) (149089/100000) .defect [⟨(26289993/10000000),(18301398/10000000),(50771360/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (308073/100000) (149089/100000) .defect [⟨(26153154/10000000),(18149817/10000000),(50404208/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (308073/100000) (149089/100000) .defect [⟨(26017366/10000000),(18000302/10000000),(50038806/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (308073/100000) (149089/100000) .defect [⟨(25880028/10000000),(17850907/10000000),(49673617/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (308073/100000) (149089/100000) .defect [⟨(25738831/10000000),(17699921/10000000),(49307281/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (308073/100000) (149089/100000) .defect [⟨(25598519/10000000),(17550834/10000000),(48942543/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (308073/100000) (149089/100000) .defect [⟨(25454683/10000000),(17400396/10000000),(48576819/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (308073/100000) (149089/100000) .defect [⟨(25311562/10000000),(17251702/10000000),(48212560/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (308073/100000) (149089/100000) .defect [⟨(25167100/10000000),(17103233/10000000),(47848551/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (308073/100000) (149089/100000) .defect [⟨(24870791/10000000),(16953657/10000000),(47257314/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (308073/100000) (149089/100000) .defect [⟨(24522800/10000000),(16805705/10000000),(46585090/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (308073/100000) (149089/100000) .defect [⟨(24167235/10000000),(16656843/10000000),(45901477/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[0]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[0]'(by decide)).beta (Fifteen.Seed.band13.val.signs[0]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band13.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band416
