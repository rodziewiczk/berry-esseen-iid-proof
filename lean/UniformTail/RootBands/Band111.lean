module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band111
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨35361/32000,27361/24000⟩, ⟨-743530031/40000000000,0⟩, (RationalRange.mk (-662648263/3750000000) (3361/24000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (182813/100000) (182813/100000) .defect [⟨(3151645/10000000),(14361784/10000000),(12923989/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (182813/100000) (182813/100000) .defect [⟨(3160183/10000000),(14366163/10000000),(13048948/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (182813/100000) (182813/100000) .defect [⟨(3132263/10000000),(14121710/10000000),(13198466/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (182813/100000) (182813/100000) .defect [⟨(3079868/10000000),(13837387/10000000),(13294011/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (182813/100000) (182813/100000) .defect [⟨(3027040/10000000),(13551093/10000000),(13375128/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (182813/100000) (182813/100000) .defect [⟨(3007379/10000000),(13263014/10000000),(13441920/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (182813/100000) (182813/100000) .defect [⟨(3022473/10000000),(12973338/10000000),(13494513/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (182813/100000) (182813/100000) .defect [⟨(3035023/10000000),(12683764/10000000),(13533074/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (182813/100000) (182813/100000) .defect [⟨(3068031/10000000),(12451562/10000000),(13612728/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (182813/100000) (182813/100000) .defect [⟨(3115124/10000000),(12303679/10000000),(13783921/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (182813/100000) (182813/100000) .defect [⟨(3159787/10000000),(12149679/10000000),(13942012/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (182813/100000) (182813/100000) .defect [⟨(3201865/10000000),(11991227/10000000),(14086860/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (182813/100000) (182813/100000) .defect [⟨(3217281/10000000),(11795107/10000000),(14182271/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (182813/100000) (182813/100000) .defect [⟨(3191229/10000000),(11631261/10000000),(14024070/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band03.val.rho (Fifteen.Seed.band03.val.signs[15]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band03.val.rho (Fifteen.Seed.band03.val.signs[15]'(by decide)).beta (Fifteen.Seed.band03.val.signs[15]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band03.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band111
