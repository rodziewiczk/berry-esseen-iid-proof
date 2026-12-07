module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band448
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨-268065747/500000000,-804197241/1600000000⟩, (RationalRange.mk (-1270251379/1000000000) (-10865987737/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (312891/100000) (149089/100000) .defect [⟨(28598570/10000000),(18891895/10000000),(53286328/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (312891/100000) (149089/100000) .defect [⟨(28446324/10000000),(18800332/10000000),(52880330/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (312891/100000) (149089/100000) .defect [⟨(28288585/10000000),(18641818/10000000),(52472771/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (312891/100000) (149089/100000) .defect [⟨(28132648/10000000),(18485883/10000000),(52067701/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (312891/100000) (149089/100000) .defect [⟨(27971674/10000000),(18327625/10000000),(51661277/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (312891/100000) (149089/100000) .defect [⟨(27785364/10000000),(18152648/10000000),(51242151/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (312891/100000) (149089/100000) .defect [⟨(27621529/10000000),(17994933/10000000),(50836974/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (312891/100000) (149089/100000) .defect [⟨(27459009/10000000),(17839383/10000000),(50433911/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (312891/100000) (149089/100000) .defect [⟨(27292288/10000000),(17682089/10000000),(50029861/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (312891/100000) (149089/100000) .defect [⟨(27126715/10000000),(17526810/10000000),(49627785/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (312891/100000) (149089/100000) .defect [⟨(26959712/10000000),(17371714/10000000),(49226220/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (312891/100000) (149089/100000) .defect [⟨(26617296/10000000),(17215166/10000000),(48574132/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (312891/100000) (149089/100000) .defect [⟨(26217981/10000000),(17060469/10000000),(47836386/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (312891/100000) (149089/100000) .defect [⟨(25808341/10000000),(16904558/10000000),(47083613/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[0]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[0]'(by decide)).beta (Fifteen.Seed.band14.val.signs[0]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band448
