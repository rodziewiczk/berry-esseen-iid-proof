module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band418
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨139693/96000,71527/48000⟩, ⟨-36487317041/80000000000,-67762160219/160000000000⟩, (RationalRange.mk (-34731606451/30000000000) (-11201408773/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (149219/50000) (153907/100000) .defect [⟨(25005722/10000000),(20602430/10000000),(49046162/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (149219/50000) (153907/100000) .defect [⟨(24805004/10000000),(20246249/10000000),(48347839/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (149219/50000) (153907/100000) .defect [⟨(24559535/10000000),(19869532/10000000),(47626023/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (149219/50000) (153907/100000) .defect [⟨(24303848/10000000),(19500108/10000000),(46901094/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (149219/50000) (153907/100000) .defect [⟨(24038562/10000000),(19131276/10000000),(46173378/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (149219/50000) (153907/100000) .defect [⟨(23763938/10000000),(18763118/10000000),(45442981/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (149219/50000) (153907/100000) .defect [⟨(23483390/10000000),(18398050/10000000),(44711844/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (149219/50000) (153907/100000) .defect [⟨(23191239/10000000),(18031703/10000000),(43976578/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (149219/50000) (153907/100000) .defect [⟨(22891251/10000000),(17666753/10000000),(43239314/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (149219/50000) (153907/100000) .defect [⟨(22583935/10000000),(17303428/10000000),(42500271/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (149219/50000) (153907/100000) .defect [⟨(22244702/10000000),(16923681/10000000),(41744957/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (149219/50000) (153907/100000) .defect [⟨(21924679/10000000),(16564669/10000000),(41003216/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (149219/50000) (153907/100000) .defect [⟨(21157225/10000000),(16207945/10000000),(39565579/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (149219/50000) (153907/100000) .defect [⟨(20320416/10000000),(15836711/10000000),(38021380/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[2]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[2]'(by decide)).beta (Fifteen.Seed.band13.val.signs[2]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band13.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band418
