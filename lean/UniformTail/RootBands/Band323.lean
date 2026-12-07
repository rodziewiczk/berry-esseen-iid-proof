module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band323
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨12961/9600,132971/96000⟩, ⟨-30615563329/80000000000,-7065129999/20000000000⟩, (RationalRange.mk (-29179488943/30000000000) (-1073242733/1875000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (274349/100000) (149089/100000) .defect [⟨(18403159/10000000),(19609708/10000000),(41652737/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (274349/100000) (149089/100000) .defect [⟨(18291935/10000000),(19248834/10000000),(41132371/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (274349/100000) (149089/100000) .defect [⟨(18141551/10000000),(18857980/10000000),(40582462/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (274349/100000) (149089/100000) .defect [⟨(18007018/10000000),(18492224/10000000),(40041392/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (274349/100000) (149089/100000) .defect [⟨(17834958/10000000),(18112254/10000000),(39472526/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (274349/100000) (149089/100000) .defect [⟨(17677143/10000000),(17759230/10000000),(38911735/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (274349/100000) (149089/100000) .defect [⟨(17486786/10000000),(17387728/10000000),(38327033/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (274349/100000) (149089/100000) .defect [⟨(17285749/10000000),(17016459/10000000),(37733603/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (274349/100000) (149089/100000) .defect [⟨(17076146/10000000),(16647064/10000000),(37133011/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (274349/100000) (149089/100000) .defect [⟨(16858444/10000000),(16279762/10000000),(36525677/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (274349/100000) (149089/100000) .defect [⟨(16656648/10000000),(15934488/10000000),(35928123/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (274349/100000) (149089/100000) .defect [⟨(16423726/10000000),(15571523/10000000),(35308209/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (274349/100000) (149089/100000) .defect [⟨(15941615/10000000),(15193218/10000000),(34256356/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (274349/100000) (149089/100000) .defect [⟨(15354946/10000000),(14836332/10000000),(32970113/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[3]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[3]'(by decide)).beta (Fifteen.Seed.band10.val.signs[3]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band10.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band323
