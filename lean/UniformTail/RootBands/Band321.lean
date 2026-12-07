module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band321
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨12961/9600,132971/96000⟩, ⟨-7065129999/16000000000,-16485303331/40000000000⟩, (RationalRange.mk (-31126526281/30000000000) (-3013204891/3750000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (279167/100000) (69727/50000) .defect [⟨(20039095/10000000),(18217850/10000000),(44505981/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (279167/100000) (69727/50000) .defect [⟨(19930113/10000000),(18065799/10000000),(44111184/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (279167/100000) (69727/50000) .defect [⟨(19817082/10000000),(17856863/10000000),(43713709/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (279167/100000) (69727/50000) .defect [⟨(19698635/10000000),(17646798/10000000),(43312657/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (279167/100000) (69727/50000) .defect [⟨(19577831/10000000),(17438182/10000000),(42910124/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (279167/100000) (69727/50000) .defect [⟨(19451998/10000000),(17228705/10000000),(42504324/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (279167/100000) (69727/50000) .defect [⟨(19323866/10000000),(17020642/10000000),(42097118/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (279167/100000) (69727/50000) .defect [⟨(19192241/10000000),(16812939/10000000),(41687714/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (279167/100000) (69727/50000) .defect [⟨(19056079/10000000),(16604681/10000000),(41275423/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (279167/100000) (69727/50000) .defect [⟨(18894292/10000000),(16378262/10000000),(40846036/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (279167/100000) (69727/50000) .defect [⟨(18753069/10000000),(16172202/10000000),(40430706/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (279167/100000) (69727/50000) .defect [⟨(18600385/10000000),(15966721/10000000),(39998414/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (279167/100000) (69727/50000) .defect [⟨(18230640/10000000),(15761117/10000000),(39178407/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (279167/100000) (69727/50000) .defect [⟨(17832902/10000000),(15538546/10000000),(38328061/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[1]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[1]'(by decide)).beta (Fifteen.Seed.band10.val.signs[1]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band10.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band321
