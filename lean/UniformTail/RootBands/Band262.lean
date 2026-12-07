module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band262
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨15361/12000,42083/32000⟩, ⟨-4316144809/16000000000,-38845303281/160000000000⟩, (RationalRange.mk (-3806560149/5000000000) (-2770522719/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (250261/100000) (81771/50000) .defect [⟨(12609502/10000000),(19334124/10000000),(32863423/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (250261/100000) (81771/50000) .defect [⟨(12592245/10000000),(18885667/10000000),(32555753/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (250261/100000) (81771/50000) .defect [⟨(12558482/10000000),(18435386/10000000),(32222359/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (250261/100000) (81771/50000) .defect [⟨(12511094/10000000),(17986400/10000000),(31866623/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (250261/100000) (81771/50000) .defect [⟨(12449097/10000000),(17537817/10000000),(31488651/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (250261/100000) (81771/50000) .defect [⟨(12371705/10000000),(17088910/10000000),(31088644/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (250261/100000) (81771/50000) .defect [⟨(12258137/10000000),(16621436/10000000),(30650731/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (250261/100000) (81771/50000) .defect [⟨(12154935/10000000),(16192887/10000000),(30212874/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (250261/100000) (81771/50000) .defect [⟨(12016028/10000000),(15743921/10000000),(29738820/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (250261/100000) (81771/50000) .defect [⟨(11887894/10000000),(15319096/10000000),(29266130/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (250261/100000) (81771/50000) .defect [⟨(11725821/10000000),(14875433/10000000),(28759669/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (250261/100000) (81771/50000) .defect [⟨(11553286/10000000),(14435267/10000000),(28238496/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (250261/100000) (81771/50000) .defect [⟨(11328310/10000000),(13998991/10000000),(27610387/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (250261/100000) (81771/50000) .defect [⟨(10866591/10000000),(13567551/10000000),(26457138/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[6]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[6]'(by decide)).beta (Fifteen.Seed.band08.val.signs[6]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band08.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band262
