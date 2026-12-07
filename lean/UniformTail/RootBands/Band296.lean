module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band296
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨42083/32000,12961/9600⟩, ⟨-2260041349/10000000000,-15820289443/80000000000⟩, (RationalRange.mk (-11026841233/15000000000) (-1701171371/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (250261/100000) (35599/20000) .defect [⟨(12174559/10000000),(20335853/10000000),(31248556/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (250261/100000) (35599/20000) .defect [⟨(12228671/10000000),(19816540/10000000),(31023316/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (250261/100000) (35599/20000) .defect [⟨(12235032/10000000),(19269596/10000000),(30737101/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (250261/100000) (35599/20000) .defect [⟨(12217041/10000000),(18718920/10000000),(30411366/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (250261/100000) (35599/20000) .defect [⟨(12178742/10000000),(18168992/10000000),(30051270/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (250261/100000) (35599/20000) .defect [⟨(12117053/10000000),(17617190/10000000),(29656074/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (250261/100000) (35599/20000) .defect [⟨(12011901/10000000),(17044398/10000000),(29211675/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (250261/100000) (35599/20000) .defect [⟨(11908959/10000000),(16504052/10000000),(28755094/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (250261/100000) (35599/20000) .defect [⟨(11763097/10000000),(15953875/10000000),(28252356/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (250261/100000) (35599/20000) .defect [⟨(11600306/10000000),(15407661/10000000),(27724665/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (250261/100000) (35599/20000) .defect [⟨(11419089/10000000),(14863899/10000000),(27171693/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (250261/100000) (35599/20000) .defect [⟨(11221788/10000000),(14324563/10000000),(26595960/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (250261/100000) (35599/20000) .defect [⟨(11009513/10000000),(13790416/10000000),(25998926/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (250261/100000) (35599/20000) .defect [⟨(10455761/10000000),(13242532/10000000),(24701175/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[8]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[8]'(by decide)).beta (Fifteen.Seed.band09.val.signs[8]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band09.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band296
