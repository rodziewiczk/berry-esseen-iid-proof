module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band293
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨42083/32000,12961/9600⟩, ⟨-24860454839/80000000000,-2260041349/8000000000⟩, (RationalRange.mk (-25509033107/30000000000) (-5468413361/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (32487/12500) (81771/50000) .defect [⟨(14924980/10000000),(19782551/10000000),(36408554/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (32487/12500) (81771/50000) .defect [⟨(14878923/10000000),(19337175/10000000),(36001144/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (32487/12500) (81771/50000) .defect [⟨(14818617/10000000),(18893037/10000000),(35574191/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (32487/12500) (81771/50000) .defect [⟨(14740935/10000000),(18447193/10000000),(35126144/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (32487/12500) (81771/50000) .defect [⟨(14625678/10000000),(17980475/10000000),(34642684/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (32487/12500) (81771/50000) .defect [⟨(14518321/10000000),(17536236/10000000),(34158475/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (32487/12500) (81771/50000) .defect [⟨(14373471/10000000),(17083743/10000000),(33640258/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (32487/12500) (81771/50000) .defect [⟨(14239835/10000000),(16659233/10000000),(33124687/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (32487/12500) (81771/50000) .defect [⟨(14069094/10000000),(16214550/10000000),(32576425/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (32487/12500) (81771/50000) .defect [⟨(13886568/10000000),(15772546/10000000),(32014595/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (32487/12500) (81771/50000) .defect [⟨(13693812/10000000),(15334428/10000000),(31440655/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (32487/12500) (81771/50000) .defect [⟨(13489560/10000000),(14898851/10000000),(30853941/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (32487/12500) (81771/50000) .defect [⟨(13175634/10000000),(14467120/10000000),(30054952/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (32487/12500) (81771/50000) .defect [⟨(12636196/10000000),(14039612/10000000),(28792410/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[5]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[5]'(by decide)).beta (Fifteen.Seed.band09.val.signs[5]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band09.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band293
