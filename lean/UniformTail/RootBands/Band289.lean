module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band289
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨42083/32000,12961/9600⟩, ⟨-6780124047/16000000000,-15820289443/40000000000⟩, (RationalRange.mk (-1844074853/1875000000) (-1444165453/1875000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (274349/100000) (33659/25000) .defect [⟨(18243490/10000000),(17761571/10000000),(42432318/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (274349/100000) (33659/25000) .defect [⟨(18151145/10000000),(17633078/10000000),(42086524/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (274349/100000) (33659/25000) .defect [⟨(18078193/10000000),(17456787/10000000),(41754152/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (274349/100000) (33659/25000) .defect [⟨(17977660/10000000),(17259063/10000000),(41401640/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (274349/100000) (33659/25000) .defect [⟨(17874995/10000000),(17062709/10000000),(41047231/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (274349/100000) (33659/25000) .defect [⟨(17768094/10000000),(16865819/10000000),(40689455/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (274349/100000) (33659/25000) .defect [⟨(17659107/10000000),(16670262/10000000),(40329869/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (274349/100000) (33659/25000) .defect [⟨(17547095/10000000),(16475166/10000000),(39967827/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (274349/100000) (33659/25000) .defect [⟨(17431233/10000000),(16279769/10000000),(39602766/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (274349/100000) (33659/25000) .defect [⟨(17313445/10000000),(16085721/10000000),(39236072/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (274349/100000) (33659/25000) .defect [⟨(17192096/10000000),(15891548/10000000),(38866600/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (274349/100000) (33659/25000) .defect [⟨(17047653/10000000),(15680264/10000000),(38480478/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (274349/100000) (33659/25000) .defect [⟨(16734327/10000000),(15487676/10000000),(37748971/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (274349/100000) (33659/25000) .defect [⟨(16416885/10000000),(15296422/10000000),(37005494/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[1]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band09.val.rho (Fifteen.Seed.band09.val.signs[1]'(by decide)).beta (Fifteen.Seed.band09.val.signs[1]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band09.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band289
