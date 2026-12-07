module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band148
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨27361/24000,22561/19200⟩, ⟨103220317/1250000000,103220317/1000000000⟩, (RationalRange.mk (224533/240000000) (2748896407/7500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (86589/50000) (211719/100000) .defect [⟨(4858259/10000000),(17013009/10000000),(12098155/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (86589/50000) (211719/100000) .defect [⟨(4929774/10000000),(17158013/10000000),(12446738/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (86589/50000) (211719/100000) .defect [⟨(4934030/10000000),(17085582/10000000),(12774871/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (86589/50000) (211719/100000) .defect [⟨(4945514/10000000),(17015426/10000000),(13105926/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (86589/50000) (211719/100000) .defect [⟨(4927571/10000000),(16903535/10000000),(13392208/10000000)⟩,⟨(3204446/10000000),(9449431/10000000),(8432425/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (86589/50000) (211719/100000) .defect [⟨(4924363/10000000),(16802933/10000000),(13699117/10000000)⟩,⟨(3203197/10000000),(9319466/10000000),(8678334/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (86589/50000) (211719/100000) .defect [⟨(4901653/10000000),(16672439/10000000),(13974110/10000000)⟩,⟨(3201487/10000000),(9184184/10000000),(8912049/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (86589/50000) (211719/100000) .defect [⟨(4894133/10000000),(16553815/10000000),(14259297/10000000)⟩,⟨(3200076/10000000),(9047841/10000000),(9084193/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (86589/50000) (211719/100000) .defect [⟨(4867276/10000000),(16405400/10000000),(14509438/10000000)⟩,⟨(3240238/10000000),(8906740/10000000),(9216453/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (86589/50000) (211719/100000) .defect [⟨(4867048/10000000),(16282752/10000000),(14782487/10000000)⟩,⟨(3284299/10000000),(8766669/10000000),(9349716/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (86589/50000) (211719/100000) .defect [⟨(4836745/10000000),(16117233/10000000),(15005994/10000000)⟩,⟨(3304724/10000000),(8620829/10000000),(9345261/10000000)⟩,⟨(3249134/10000000),(8380272/10000000),(8944033/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (86589/50000) (211719/100000) .live [⟨(4805006/10000000),(15943424/10000000),(15215789/10000000)⟩,⟨(3322635/10000000),(8473054/10000000),(9328179/10000000)⟩,⟨(3266607/10000000),(8242380/10000000),(8929568/10000000)⟩,⟨(3264733/10000000),(8233083/10000000),(8914859/10000000)⟩,⟨(3264670/10000000),(8232760/10000000),(8914358/10000000)⟩,⟨(3264668/10000000),(8232749/10000000),(8914341/10000000)⟩,⟨(3264668/10000000),(8232748/10000000),(8914340/10000000)⟩,⟨(3264668/10000000),(8232748/10000000),(8914340/10000000)⟩] (.live ⟨⟨79577540526265614951/178895656780000000000,99318116253734385049/215670155460000000000⟩,⟨8944782839/9965847493,10783507773/9965847493⟩,⟨(3264668/10000000),(8232748/10000000),(8914340/10000000)⟩⟩))
  | ⟨12, _⟩ => (RootProjection.mk (86589/50000) (211719/100000) .live [⟨(4772034/10000000),(15761552/10000000),(15411562/10000000)⟩,⟨(3338422/10000000),(8323624/10000000),(9300793/10000000)⟩,⟨(3282168/10000000),(8102747/10000000),(8905109/10000000)⟩,⟨(3280215/10000000),(8093580/10000000),(8890022/10000000)⟩,⟨(3280148/10000000),(8093251/10000000),(8889489/10000000)⟩,⟨(3280145/10000000),(8093239/10000000),(8889471/10000000)⟩,⟨(3280145/10000000),(8093239/10000000),(8889470/10000000)⟩,⟨(3280145/10000000),(8093239/10000000),(8889470/10000000)⟩] (.live ⟨⟨78654406526265614951/177972522780000000000,99318116253734385049/214745229420000000000⟩,⟨8898626139/9965847493,10737261471/9965847493⟩,⟨(3280145/10000000),(8093239/10000000),(8889470/10000000)⟩⟩))
  | ⟨13, _⟩ => (RootProjection.mk (86589/50000) (211719/100000) .geometry [⟨(4738042/10000000),(15571856/10000000),(15523870/10000000)⟩,⟨(3325529/10000000),(8172816/10000000),(9109208/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band04.val.rho (Fifteen.Seed.band04.val.signs[20]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band04.val.rho (Fifteen.Seed.band04.val.signs[20]'(by decide)).beta (Fifteen.Seed.band04.val.signs[20]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band04.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band148
