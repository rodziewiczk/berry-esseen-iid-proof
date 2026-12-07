module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band083
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨51361/48000,35361/32000⟩, ⟨7778969991/160000000000,2592989997/40000000000⟩, (RationalRange.mk (-10321133/2500000000) (2286351461/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (4209/2500) (187631/100000) .defect [⟨(3455119/10000000),(14969418/10000000),(10828280/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (4209/2500) (187631/100000) .defect [⟨(3486363/10000000),(15009229/10000000),(11028049/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (4209/2500) (187631/100000) .defect [⟨(3475169/10000000),(14925088/10000000),(11211604/10000000)⟩,⟨(2153892/10000000),(8114204/10000000),(6877561/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (4209/2500) (187631/100000) .defect [⟨(3463079/10000000),(14836603/10000000),(11390039/10000000)⟩,⟨(2154056/10000000),(8026839/10000000),(7034623/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (4209/2500) (187631/100000) .defect [⟨(3471453/10000000),(14775394/10000000),(11596603/10000000)⟩,⟨(2154510/10000000),(7940522/10000000),(7192079/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (4209/2500) (187631/100000) .defect [⟨(3457714/10000000),(14678470/10000000),(11764016/10000000)⟩,⟨(2154743/10000000),(7850519/10000000),(7342083/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (4209/2500) (187631/100000) .defect [⟨(3443225/10000000),(14577393/10000000),(11925761/10000000)⟩,⟨(2155085/10000000),(7759348/10000000),(7472869/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (4209/2500) (187631/100000) .defect [⟨(3428037/10000000),(14472234/10000000),(12081678/10000000)⟩,⟨(2155843/10000000),(7667490/10000000),(7565639/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (4209/2500) (187631/100000) .defect [⟨(3412204/10000000),(14363063/10000000),(12237469/10000000)⟩,⟨(2161219/10000000),(7574264/10000000),(7655366/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (4209/2500) (187631/100000) .defect [⟨(3395783/10000000),(14249957/10000000),(12387650/10000000)⟩,⟨(2182191/10000000),(7480153/10000000),(7724712/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (4209/2500) (187631/100000) .live [⟨(3378832/10000000),(14132993/10000000),(12531320/10000000)⟩,⟨(2197061/10000000),(7385251/10000000),(7744195/10000000)⟩,⟨(2170853/10000000),(7214049/10000000),(7480801/10000000)⟩,⟨(2170325/10000000),(7209792/10000000),(7474832/10000000)⟩,⟨(2170314/10000000),(7209702/10000000),(7474708/10000000)⟩,⟨(2170314/10000000),(7209700/10000000),(7474706/10000000)⟩,⟨(2170314/10000000),(7209700/10000000),(7474706/10000000)⟩,⟨(2170314/10000000),(7209700/10000000),(7474706/10000000)⟩] (.live ⟨⟨1162279855267994477/2492461502600000000,3990544941996016569/8377569989150000000⟩,⟨12462307513/13317565580,167551399783/159810786960⟩,⟨(2170314/10000000),(7209700/10000000),(7474706/10000000)⟩⟩))
  | ⟨11, _⟩ => (RootProjection.mk (4209/2500) (187631/100000) .live [⟨(3361410/10000000),(14012254/10000000),(12668357/10000000)⟩,⟨(2211336/10000000),(7289654/10000000),(7759528/10000000)⟩,⟨(2184849/10000000),(7124397/10000000),(7498301/10000000)⟩,⟨(2184294/10000000),(7120165/10000000),(7492183/10000000)⟩,⟨(2184283/10000000),(7120072/10000000),(7492052/10000000)⟩,⟨(2184282/10000000),(7120071/10000000),(7492049/10000000)⟩,⟨(2184282/10000000),(7120070/10000000),(7492049/10000000)⟩,⟨(2184282/10000000),(7120070/10000000),(7492049/10000000)⟩] (.live ⟨⟨1154263131267994477/2484444778600000000,3990544941996016569/8353497589150000000⟩,⟨12422223893/13317565580,167069951783/159810786960⟩,⟨(2184282/10000000),(7120070/10000000),(7492049/10000000)⟩⟩))
  | ⟨12, _⟩ => (RootProjection.mk (4209/2500) (187631/100000) .live [⟨(3343578/10000000),(13887826/10000000),(12798646/10000000)⟩,⟨(2224998/10000000),(7193455/10000000),(7770703/10000000)⟩,⟨(2198300/10000000),(7034106/10000000),(7511850/10000000)⟩,⟨(2197719/10000000),(7029909/10000000),(7505595/10000000)⟩,⟨(2197707/10000000),(7029814/10000000),(7505456/10000000)⟩,⟨(2197706/10000000),(7029812/10000000),(7505453/10000000)⟩,⟨(2197706/10000000),(7029812/10000000),(7505453/10000000)⟩,⟨(2197706/10000000),(7029812/10000000),(7505453/10000000)⟩] (.live ⟨⟨1146246456067994477/2476428103400000000,3990544941996016569/8329425201950000000⟩,⟨12382140517/13317565580,166588504039/159810786960⟩,⟨(2197706/10000000),(7029812/10000000),(7505453/10000000)⟩⟩))
  | ⟨13, _⟩ => (RootProjection.mk (4209/2500) (187631/100000) .geometry [⟨(3325402/10000000),(13759797/10000000),(12846400/10000000)⟩,⟨(2221830/10000000),(7096483/10000000),(7652346/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band02.val.rho (Fifteen.Seed.band02.val.signs[19]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band02.val.rho (Fifteen.Seed.band02.val.signs[19]'(by decide)).beta (Fifteen.Seed.band02.val.signs[19]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band02.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band083
