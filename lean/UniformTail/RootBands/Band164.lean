module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band164
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨22561/19200,19361/16000⟩, ⟨-5391533283/20000000000,-19768955371/80000000000⟩, (RationalRange.mk (-131206701/200000000) (-987509281/2500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (23099/10000) (144271/100000) .defect [⟨(9883122/10000000),(16640550/10000000),(29462606/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (23099/10000) (144271/100000) .defect [⟨(9846457/10000000),(16423168/10000000),(29268639/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (23099/10000) (144271/100000) .defect [⟨(9818574/10000000),(16159941/10000000),(29078196/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (23099/10000) (144271/100000) .defect [⟨(9804175/10000000),(15918492/10000000),(28895875/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (23099/10000) (144271/100000) .defect [⟨(9767215/10000000),(15656291/10000000),(28687262/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (23099/10000) (144271/100000) .defect [⟨(9713771/10000000),(15383169/10000000),(28458508/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (23099/10000) (144271/100000) .defect [⟨(9685818/10000000),(15152635/10000000),(28249814/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (23099/10000) (144271/100000) .defect [⟨(9635843/10000000),(14902719/10000000),(28016061/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (23099/10000) (144271/100000) .defect [⟨(9570807/10000000),(14641338/10000000),(27764114/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (23099/10000) (144271/100000) .defect [⟨(9512686/10000000),(14393109/10000000),(27514965/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (23099/10000) (144271/100000) .defect [⟨(9450636/10000000),(14145841/10000000),(27258465/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (23099/10000) (144271/100000) .defect [⟨(9374969/10000000),(13888712/10000000),(26985591/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (23099/10000) (144271/100000) .defect [⟨(9274911/10000000),(13643645/10000000),(26634700/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (23099/10000) (144271/100000) .defect [⟨(9062667/10000000),(13390152/10000000),(26001096/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[4]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band05.val.rho (Fifteen.Seed.band05.val.signs[4]'(by decide)).beta (Fifteen.Seed.band05.val.signs[4]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band05.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band164
