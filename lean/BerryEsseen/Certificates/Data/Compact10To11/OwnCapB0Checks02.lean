module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.Compact10To11.OwnCapB0Data

@[expose] public section

namespace BerryEsseen

private theorem ownCap1011B0Sl02_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Sl02_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Sl02_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip30_dbase :
    computeStripDBaseHi ownCap1011B0Strip30.rhoLo ownCap1011B0Strip30.rhoHi ownCap1011B0Strip30.R
      ownCap1011B0Strip30.bRhoHiHi ownCap1011B0Strip30.bRhoLoHi ownCap1011B0Strip30.sRhoLo = some ⟨false, 2335754496127066269⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip30_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip30 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S30G0_head :
    checkSupportHGroupHeader ⟨831, 800⟩ ownCap1011B0S30G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S30G0B0_bds :
    computeSubcellBounds ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ⟨493597039637, 500000000000⟩ ⟨false, 2335754496127066269⟩
      ⟨800, 831⟩ ⟨1, 1⟩ ownCap1011B0S30G0B0 =
      some (⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩, ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩, ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩, ⟨⟨false, 62101414153263042⟩, ⟨false, 62101414153263042⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S30G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c
      ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 62101414153263042⟩, ⟨false, 62101414153263042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S30G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1816532087796044⟩, ⟨false, 94376189743175823⟩), (⟨false, 1942519333185410⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S30G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c
      ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 62101414153263042⟩, ⟨false, 62101414153263042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S30G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5815897639909090⟩, ⟨false, 34165297818867432⟩), (⟨false, 5659970277179907⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S30G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c
      ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 62101414153263042⟩, ⟨false, 62101414153263042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S30G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2905773346538961⟩, ⟨false, 4585195693079915⟩), (⟨false, 2360390049041575⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S30G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c
      ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S30G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 143695525825250⟩, ⟨false, 79237464949181⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S30G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c
      ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S30G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 346090121251118⟩, ⟨false, 220554429994440⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S30G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c
      ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S30G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1484682899734096⟩, ⟨false, 1170714924909779⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S30G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c
      ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S30G0B0.highPanels =
      [some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3275999253684176⟩, ⟨false, 2901561059668612⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S30G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c
      ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S30G0B0.highPanels =
      [some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4494680935630474⟩, ⟨false, 4279455966810951⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S30G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c
      ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S30G0B0.highPanels =
      [some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3129152089183696⟩, ⟨false, 3095458503380536⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S30G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c
      ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S30G0B0.highPanels =
      [some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299294881884457⟩, ⟨false, 299253034346136⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S30G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ⟨493597039637, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨800, 831⟩ ⟨1, 1⟩ ownCap1011B0S30G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1816532087796044⟩, ⟨false, 94376189743175823⟩), (⟨false, 1942519333185410⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5815897639909090⟩, ⟨false, 34165297818867432⟩), (⟨false, 5659970277179907⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2905773346538961⟩, ⟨false, 4585195693079915⟩), (⟨false, 2360390049041575⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 143695525825250⟩, ⟨false, 79237464949181⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 346090121251118⟩, ⟨false, 220554429994440⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1484682899734096⟩, ⟨false, 1170714924909779⟩]⟩,
      some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3275999253684176⟩, ⟨false, 2901561059668612⟩]⟩,
      some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4494680935630474⟩, ⟨false, 4279455966810951⟩]⟩,
      some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3129152089183696⟩, ⟨false, 3095458503380536⟩]⟩,
      some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299294881884457⟩, ⟨false, 299253034346136⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S30G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ⟨493597039637, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2335754496127066269⟩ ⟨800, 831⟩ ⟨1, 1⟩ ownCap1011B0S30G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S30G0B0_bds ownCap1011B0Sl02_a0_eq ownCap1011B0Sl02_endN_eq ownCap1011B0Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 62101414153263042⟩, ⟨false, 62101414153263042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S30G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S30G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 62101414153263042⟩, ⟨false, 62101414153263042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S30G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S30G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 62101414153263042⟩, ⟨false, 62101414153263042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S30G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S30G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 62101414153263042⟩, ⟨false, 62101414153263042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S30G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S30G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S30G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S30G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S30G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S30G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S30G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S30G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S30G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S30G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S30G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S30G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S30G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S30G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S30G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ownCap1011B0S30G0B0.c ⟨⟨false, 2335754496127066269⟩, ⟨false, 2335754496127066269⟩⟩ ⟨⟨false, 1326678098687304779⟩, ⟨false, 1326678098687304779⟩⟩ ⟨⟨false, 3345054823268491⟩, ⟨false, 3345054823268491⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S30G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S30G0B0_fin

private theorem ownCap1011B0S30G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨83, 80⟩ ⟨831, 800⟩ ⟨23, 10⟩ ⟨493597039637, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2335754496127066269⟩ ownCap1011B0S30G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S30G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S30G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S30G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip30_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip30 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip30_head ownCap1011B0Strip30_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S30G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S30G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip31_dbase :
    computeStripDBaseHi ownCap1011B0Strip31.rhoLo ownCap1011B0Strip31.rhoHi ownCap1011B0Strip31.R
      ownCap1011B0Strip31.bRhoHiHi ownCap1011B0Strip31.bRhoLoHi ownCap1011B0Strip31.sRhoLo = some ⟨false, 2336723615279070226⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip31_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip31 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S31G0_head :
    checkSupportHGroupHeader ⟨26, 25⟩ ownCap1011B0S31G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S31G0B0_bds :
    computeSubcellBounds ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ⟨493392328073, 500000000000⟩ ⟨false, 2336723615279070226⟩
      ⟨25, 26⟩ ⟨1, 1⟩ ownCap1011B0S31G0B0 =
      some (⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩, ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩, ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩, ⟨⟨false, 63106011129808887⟩, ⟨false, 63106011129808887⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S31G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c
      ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 63106011129808887⟩, ⟨false, 63106011129808887⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S31G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1842529497232813⟩, ⟨false, 94376189743175823⟩), (⟨false, 1970343532405730⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S31G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c
      ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 63106011129808887⟩, ⟨false, 63106011129808887⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S31G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5877612810958411⟩, ⟨false, 34165297818867432⟩), (⟨false, 5720369869561003⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S31G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c
      ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 63106011129808887⟩, ⟨false, 63106011129808887⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S31G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2929161664626137⟩, ⟨false, 4585195693079915⟩), (⟨false, 2379434182031049⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S31G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c
      ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S31G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 144517252027146⟩, ⟨false, 79717509385986⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S31G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c
      ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S31G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 354971294166605⟩, ⟨false, 226409474838997⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S31G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c
      ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S31G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1500126727144154⟩, ⟨false, 1184041966503904⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S31G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c
      ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S31G0B0.highPanels =
      [some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3298285699708060⟩, ⟨false, 2923204009474840⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S31G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c
      ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S31G0B0.highPanels =
      [some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4513057248832328⟩, ⟨false, 4298647967138554⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S31G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c
      ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S31G0B0.highPanels =
      [some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3134736758276626⟩, ⟨false, 3101521344579792⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S31G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c
      ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S31G0B0.highPanels =
      [some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299339211824645⟩, ⟨false, 299301783711387⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S31G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ⟨493392328073, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨25, 26⟩ ⟨1, 1⟩ ownCap1011B0S31G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1842529497232813⟩, ⟨false, 94376189743175823⟩), (⟨false, 1970343532405730⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5877612810958411⟩, ⟨false, 34165297818867432⟩), (⟨false, 5720369869561003⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2929161664626137⟩, ⟨false, 4585195693079915⟩), (⟨false, 2379434182031049⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 144517252027146⟩, ⟨false, 79717509385986⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 354971294166605⟩, ⟨false, 226409474838997⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1500126727144154⟩, ⟨false, 1184041966503904⟩]⟩,
      some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3298285699708060⟩, ⟨false, 2923204009474840⟩]⟩,
      some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4513057248832328⟩, ⟨false, 4298647967138554⟩]⟩,
      some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3134736758276626⟩, ⟨false, 3101521344579792⟩]⟩,
      some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299339211824645⟩, ⟨false, 299301783711387⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S31G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ⟨493392328073, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2336723615279070226⟩ ⟨25, 26⟩ ⟨1, 1⟩ ownCap1011B0S31G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S31G0B0_bds ownCap1011B0Sl02_a0_eq ownCap1011B0Sl02_endN_eq ownCap1011B0Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 63106011129808887⟩, ⟨false, 63106011129808887⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S31G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S31G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 63106011129808887⟩, ⟨false, 63106011129808887⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S31G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S31G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 63106011129808887⟩, ⟨false, 63106011129808887⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S31G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S31G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 63106011129808887⟩, ⟨false, 63106011129808887⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S31G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S31G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S31G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S31G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S31G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S31G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S31G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S31G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S31G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S31G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S31G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S31G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S31G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S31G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S31G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ownCap1011B0S31G0B0.c ⟨⟨false, 2336723615279070226⟩, ⟨false, 2336723615279070226⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154185521567⟩, ⟨false, 3454154185521567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S31G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S31G0B0_fin

private theorem ownCap1011B0S31G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨831, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ⟨493392328073, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2336723615279070226⟩ ownCap1011B0S31G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S31G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S31G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S31G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip31_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip31 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip31_head ownCap1011B0Strip31_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S31G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S31G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip32_dbase :
    computeStripDBaseHi ownCap1011B0Strip32.rhoLo ownCap1011B0Strip32.rhoHi ownCap1011B0Strip32.R
      ownCap1011B0Strip32.bRhoHiHi ownCap1011B0Strip32.bRhoLoHi ownCap1011B0Strip32.sRhoLo = some ⟨false, 2337692997723758190⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip32_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip32 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S32G0_head :
    checkSupportHGroupHeader ⟨833, 800⟩ ownCap1011B0S32G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S32G0B0_bds :
    computeSubcellBounds ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ⟨246593865347, 250000000000⟩ ⟨false, 2337692997723758190⟩
      ⟨800, 833⟩ ⟨1, 1⟩ ownCap1011B0S32G0B0 =
      some (⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩, ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩, ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩, ⟨⟨false, 64095538167046567⟩, ⟨false, 64095538167046567⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S32G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c
      ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 64095538167046567⟩, ⟨false, 64095538167046567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S32G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1868181874725026⟩, ⟨false, 94376189743175823⟩), (⟨false, 1997798145940435⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S32G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c
      ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 64095538167046567⟩, ⟨false, 64095538167046567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S32G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5938728180422587⟩, ⟨false, 34165297818867432⟩), (⟨false, 5780179299883108⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S32G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c
      ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 64095538167046567⟩, ⟨false, 64095538167046567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S32G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2952297623690639⟩, ⟨false, 4585195693079915⟩), (⟨false, 2398271633534051⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S32G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c
      ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S32G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 145344198686286⟩, ⟨false, 80200662740360⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S32G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c
      ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S32G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 364195332604801⟩, ⟨false, 232501998974127⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S32G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c
      ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S32G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1515675307316315⟩, ⟨false, 1197472619924009⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S32G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c
      ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S32G0B0.highPanels =
      [some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3320637954555437⟩, ⟨false, 2944925126057037⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S32G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c
      ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S32G0B0.highPanels =
      [some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4531416626865157⟩, ⟨false, 4317829890816656⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S32G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c
      ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S32G0B0.highPanels =
      [some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3140276565658582⟩, ⟨false, 3107536539896057⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S32G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c
      ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S32G0B0.highPanels =
      [some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299380876103667⟩, ⟨false, 299347602893451⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S32G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ⟨246593865347, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨800, 833⟩ ⟨1, 1⟩ ownCap1011B0S32G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1868181874725026⟩, ⟨false, 94376189743175823⟩), (⟨false, 1997798145940435⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5938728180422587⟩, ⟨false, 34165297818867432⟩), (⟨false, 5780179299883108⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2952297623690639⟩, ⟨false, 4585195693079915⟩), (⟨false, 2398271633534051⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 145344198686286⟩, ⟨false, 80200662740360⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 364195332604801⟩, ⟨false, 232501998974127⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1515675307316315⟩, ⟨false, 1197472619924009⟩]⟩,
      some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3320637954555437⟩, ⟨false, 2944925126057037⟩]⟩,
      some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4531416626865157⟩, ⟨false, 4317829890816656⟩]⟩,
      some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3140276565658582⟩, ⟨false, 3107536539896057⟩]⟩,
      some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299380876103667⟩, ⟨false, 299347602893451⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S32G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ⟨246593865347, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2337692997723758190⟩ ⟨800, 833⟩ ⟨1, 1⟩ ownCap1011B0S32G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S32G0B0_bds ownCap1011B0Sl02_a0_eq ownCap1011B0Sl02_endN_eq ownCap1011B0Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 64095538167046567⟩, ⟨false, 64095538167046567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S32G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S32G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 64095538167046567⟩, ⟨false, 64095538167046567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S32G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S32G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 64095538167046567⟩, ⟨false, 64095538167046567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S32G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S32G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 64095538167046567⟩, ⟨false, 64095538167046567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S32G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S32G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S32G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S32G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S32G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S32G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S32G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S32G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S32G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S32G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S32G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S32G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S32G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S32G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S32G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ownCap1011B0S32G0B0.c ⟨⟨false, 2337692997723758190⟩, ⟨false, 2337692997723758190⟩⟩ ⟨⟨false, 1337888201531205280⟩, ⟨false, 1337888201531205280⟩⟩ ⟨⟨false, 3563328462959199⟩, ⟨false, 3563328462959199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S32G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S32G0B0_fin

private theorem ownCap1011B0S32G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨26, 25⟩ ⟨833, 800⟩ ⟨23, 10⟩ ⟨246593865347, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2337692997723758190⟩ ownCap1011B0S32G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S32G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S32G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S32G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip32_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip32 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip32_head ownCap1011B0Strip32_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S32G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S32G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip33_dbase :
    computeStripDBaseHi ownCap1011B0Strip33.rhoLo ownCap1011B0Strip33.rhoHi ownCap1011B0Strip33.R
      ownCap1011B0Strip33.bRhoHiHi ownCap1011B0Strip33.bRhoLoHi ownCap1011B0Strip33.sRhoLo = some ⟨false, 2338662643345838010⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip33_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip33 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S33G0_head :
    checkSupportHGroupHeader ⟨417, 400⟩ ownCap1011B0S33G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S33G0B0_bds :
    computeSubcellBounds ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ⟨9859664949, 10000000000⟩ ⟨false, 2338662643345838010⟩
      ⟨400, 417⟩ ⟨1, 1⟩ ownCap1011B0S33G0B0 =
      some (⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩, ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩, ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩, ⟨⟨false, 65070682987360665⟩, ⟨false, 65070682987360665⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S33G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c
      ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 65070682987360665⟩, ⟨false, 65070682987360665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S33G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1893503341667305⟩, ⟨false, 94376189743175823⟩), (⟨false, 2024898312604080⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S33G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c
      ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 65070682987360665⟩, ⟨false, 65070682987360665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S33G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5999262667899233⟩, ⟨false, 34165297818867432⟩), (⟨false, 5839417277324850⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S33G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c
      ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 65070682987360665⟩, ⟨false, 65070682987360665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S33G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2975267843992298⟩, ⟨false, 4585195693079915⟩), (⟨false, 2416973161774002⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S33G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c
      ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S33G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 146176417686069⟩, ⟨false, 80686952283707⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S33G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c
      ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S33G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 373778101955120⟩, ⟨false, 238844424371109⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S33G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c
      ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S33G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1531328820199034⟩, ⟨false, 1211007185660814⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S33G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c
      ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S33G0B0.highPanels =
      [some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3343055596265969⟩, ⟨false, 2966724038477254⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S33G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c
      ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S33G0B0.highPanels =
      [some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4549758490274707⟩, ⟨false, 4337001083406622⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S33G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c
      ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S33G0B0.highPanels =
      [some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3145771347898248⟩, ⟨false, 3113503884906180⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S33G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c
      ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S33G0B0.highPanels =
      [some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299419877227945⟩, ⟨false, 299390494420567⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S33G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ⟨9859664949, 10000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨400, 417⟩ ⟨1, 1⟩ ownCap1011B0S33G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1893503341667305⟩, ⟨false, 94376189743175823⟩), (⟨false, 2024898312604080⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5999262667899233⟩, ⟨false, 34165297818867432⟩), (⟨false, 5839417277324850⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2975267843992298⟩, ⟨false, 4585195693079915⟩), (⟨false, 2416973161774002⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 146176417686069⟩, ⟨false, 80686952283707⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 373778101955120⟩, ⟨false, 238844424371109⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1531328820199034⟩, ⟨false, 1211007185660814⟩]⟩,
      some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3343055596265969⟩, ⟨false, 2966724038477254⟩]⟩,
      some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4549758490274707⟩, ⟨false, 4337001083406622⟩]⟩,
      some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3145771347898248⟩, ⟨false, 3113503884906180⟩]⟩,
      some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299419877227945⟩, ⟨false, 299390494420567⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S33G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ⟨9859664949, 10000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2338662643345838010⟩ ⟨400, 417⟩ ⟨1, 1⟩ ownCap1011B0S33G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S33G0B0_bds ownCap1011B0Sl02_a0_eq ownCap1011B0Sl02_endN_eq ownCap1011B0Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 65070682987360665⟩, ⟨false, 65070682987360665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S33G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S33G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 65070682987360665⟩, ⟨false, 65070682987360665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S33G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S33G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 65070682987360665⟩, ⟨false, 65070682987360665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S33G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S33G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 65070682987360665⟩, ⟨false, 65070682987360665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S33G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S33G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S33G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S33G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S33G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S33G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S33G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S33G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S33G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S33G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S33G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S33G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S33G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S33G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S33G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ownCap1011B0S33G0B0.c ⟨⟨false, 2338662643345838010⟩, ⟨false, 2338662643345838010⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577679852952⟩, ⟨false, 3672577679852952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S33G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S33G0B0_fin

private theorem ownCap1011B0S33G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨833, 800⟩ ⟨417, 400⟩ ⟨23, 10⟩ ⟨9859664949, 10000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2338662643345838010⟩ ownCap1011B0S33G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S33G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S33G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S33G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip33_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip33 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip33_head ownCap1011B0Strip33_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S33G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S33G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip34_dbase :
    computeStripDBaseHi ownCap1011B0Strip34.rhoLo ownCap1011B0Strip34.rhoHi ownCap1011B0Strip34.R
      ownCap1011B0Strip34.bRhoHiHi ownCap1011B0Strip34.bRhoLoHi ownCap1011B0Strip34.sRhoLo = some ⟨false, 2339632552032323381⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip34_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip34 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S34G0_head :
    checkSupportHGroupHeader ⟨167, 160⟩ ownCap1011B0S34G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S34G0B0_bds :
    computeSubcellBounds ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ⟨123194719573, 125000000000⟩ ⟨false, 2339632552032323381⟩
      ⟨160, 167⟩ ⟨1, 1⟩ ownCap1011B0S34G0B0 =
      some (⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩, ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩, ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩, ⟨⟨false, 66032082983080134⟩, ⟨false, 66032082983080134⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S34G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c
      ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 66032082983080134⟩, ⟨false, 66032082983080134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S34G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1918507088431580⟩, ⟨false, 94376189743175823⟩), (⟨false, 2051658172307904⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S34G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c
      ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 66032082983080134⟩, ⟨false, 66032082983080134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S34G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6059234224750033⟩, ⟨false, 34165297818867432⟩), (⟨false, 5898101549175789⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S34G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c
      ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 66032082983080134⟩, ⟨false, 66032082983080134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S34G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2997999683166910⟩, ⟨false, 4585195693079915⟩), (⟨false, 2435481534253687⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S34G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c
      ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S34G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 147013963936647⟩, ⟨false, 81176406403427⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S34G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c
      ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S34G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 383736050816954⟩, ⟨false, 245449730037008⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S34G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c
      ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S34G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1547087458198392⟩, ⟨false, 1224645976115647⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S34G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c
      ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S34G0B0.highPanels =
      [some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3365538199118644⟩, ⟨false, 2988600371017716⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S34G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c
      ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S34G0B0.highPanels =
      [some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4568082260052111⟩, ⟨false, 4356160890369140⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S34G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c
      ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S34G0B0.highPanels =
      [some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3151220943784754⟩, ⟨false, 3119423177766949⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S34G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c
      ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S34G0B0.highPanels =
      [some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299456217826411⟩, ⟨false, 299430460970642⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S34G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ⟨123194719573, 125000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨160, 167⟩ ⟨1, 1⟩ ownCap1011B0S34G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1918507088431580⟩, ⟨false, 94376189743175823⟩), (⟨false, 2051658172307904⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6059234224750033⟩, ⟨false, 34165297818867432⟩), (⟨false, 5898101549175789⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2997999683166910⟩, ⟨false, 4585195693079915⟩), (⟨false, 2435481534253687⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 147013963936647⟩, ⟨false, 81176406403427⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 383736050816954⟩, ⟨false, 245449730037008⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1547087458198392⟩, ⟨false, 1224645976115647⟩]⟩,
      some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3365538199118644⟩, ⟨false, 2988600371017716⟩]⟩,
      some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4568082260052111⟩, ⟨false, 4356160890369140⟩]⟩,
      some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3151220943784754⟩, ⟨false, 3119423177766949⟩]⟩,
      some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299456217826411⟩, ⟨false, 299430460970642⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S34G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ⟨123194719573, 125000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2339632552032323381⟩ ⟨160, 167⟩ ⟨1, 1⟩ ownCap1011B0S34G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S34G0B0_bds ownCap1011B0Sl02_a0_eq ownCap1011B0Sl02_endN_eq ownCap1011B0Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 66032082983080134⟩, ⟨false, 66032082983080134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S34G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S34G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 66032082983080134⟩, ⟨false, 66032082983080134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S34G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S34G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 66032082983080134⟩, ⟨false, 66032082983080134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S34G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S34G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 66032082983080134⟩, ⟨false, 66032082983080134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S34G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S34G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S34G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S34G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S34G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S34G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S34G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S34G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S34G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S34G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S34G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S34G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S34G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S34G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S34G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ownCap1011B0S34G0B0.c ⟨⟨false, 2339632552032323381⟩, ⟨false, 2339632552032323381⟩⟩ ⟨⟨false, 1349098304375105785⟩, ⟨false, 1349098304375105785⟩⟩ ⟨⟨false, 3781901860327644⟩, ⟨false, 3781901860327644⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S34G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S34G0B0_fin

private theorem ownCap1011B0S34G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨417, 400⟩ ⟨167, 160⟩ ⟨23, 10⟩ ⟨123194719573, 125000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2339632552032323381⟩ ownCap1011B0S34G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S34G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S34G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S34G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip34_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip34 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip34_head ownCap1011B0Strip34_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S34G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S34G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip35_dbase :
    computeStripDBaseHi ownCap1011B0Strip35.rhoLo ownCap1011B0Strip35.rhoHi ownCap1011B0Strip35.R
      ownCap1011B0Strip35.bRhoHiHi ownCap1011B0Strip35.bRhoLoHi ownCap1011B0Strip35.sRhoLo = some ⟨false, 2340602723671380913⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip35_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip35 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S35G0_head :
    checkSupportHGroupHeader ⟨209, 200⟩ ownCap1011B0S35G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S35G0B0_bds :
    computeSubcellBounds ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ⟨985149246343, 1000000000000⟩ ⟨false, 2340602723671380913⟩
      ⟨200, 209⟩ ⟨1, 1⟩ ownCap1011B0S35G0B0 =
      some (⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩, ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩, ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩, ⟨⟨false, 66980330221413539⟩, ⟨false, 66980330221413539⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S35G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c
      ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 66980330221413539⟩, ⟨false, 66980330221413539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S35G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1943205458238802⟩, ⟨false, 94376189743175823⟩), (⟨false, 2078090956117079⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S35G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c
      ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 66980330221413539⟩, ⟨false, 66980330221413539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S35G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6118659901957725⟩, ⟨false, 34165297818867432⟩), (⟨false, 5956248968534967⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S35G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c
      ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 66980330221413539⟩, ⟨false, 66980330221413539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S35G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3020585088301958⟩, ⟨false, 4585195693079915⟩), (⟨false, 2453870050075824⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S35G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c
      ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S35G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 147857235267716⟩, ⟨false, 81669296907029⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S35G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c
      ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S35G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 394086223756800⟩, ⟨false, 252331468776611⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S35G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c
      ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S35G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1562951399432587⟩, ⟨false, 1238389290398275⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S35G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c
      ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S35G0B0.highPanels =
      [some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3388085333624892⟩, ⟨false, 3010553743170290⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S35G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c
      ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S35G0B0.highPanels =
      [some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4586387357644245⟩, ⟨false, 4375308657082078⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S35G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c
      ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S35G0B0.highPanels =
      [some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3156625194326511⟩, ⟨false, 3125294219216690⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S35G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c
      ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S35G0B0.highPanels =
      [some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299489900649953⟩, ⟨false, 299467505370591⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S35G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ⟨985149246343, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨200, 209⟩ ⟨1, 1⟩ ownCap1011B0S35G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1943205458238802⟩, ⟨false, 94376189743175823⟩), (⟨false, 2078090956117079⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6118659901957725⟩, ⟨false, 34165297818867432⟩), (⟨false, 5956248968534967⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3020585088301958⟩, ⟨false, 4585195693079915⟩), (⟨false, 2453870050075824⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 147857235267716⟩, ⟨false, 81669296907029⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 394086223756800⟩, ⟨false, 252331468776611⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1562951399432587⟩, ⟨false, 1238389290398275⟩]⟩,
      some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3388085333624892⟩, ⟨false, 3010553743170290⟩]⟩,
      some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4586387357644245⟩, ⟨false, 4375308657082078⟩]⟩,
      some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3156625194326511⟩, ⟨false, 3125294219216690⟩]⟩,
      some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299489900649953⟩, ⟨false, 299467505370591⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S35G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ⟨985149246343, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2340602723671380913⟩ ⟨200, 209⟩ ⟨1, 1⟩ ownCap1011B0S35G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S35G0B0_bds ownCap1011B0Sl02_a0_eq ownCap1011B0Sl02_endN_eq ownCap1011B0Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 66980330221413539⟩, ⟨false, 66980330221413539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S35G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S35G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 66980330221413539⟩, ⟨false, 66980330221413539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S35G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S35G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 66980330221413539⟩, ⟨false, 66980330221413539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S35G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S35G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 66980330221413539⟩, ⟨false, 66980330221413539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S35G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S35G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S35G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S35G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S35G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S35G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S35G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S35G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S35G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S35G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S35G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S35G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S35G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S35G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S35G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ownCap1011B0S35G0B0.c ⟨⟨false, 2340602723671380913⟩, ⟨false, 2340602723671380913⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301028424724⟩, ⟨false, 3891301028424724⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S35G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S35G0B0_fin

private theorem ownCap1011B0S35G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨167, 160⟩ ⟨209, 200⟩ ⟨23, 10⟩ ⟨985149246343, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2340602723671380913⟩ ownCap1011B0S35G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S35G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S35G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S35G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip35_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip35 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip35_head ownCap1011B0Strip35_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S35G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S35G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip36_dbase :
    computeStripDBaseHi ownCap1011B0Strip36.rhoLo ownCap1011B0Strip36.rhoHi ownCap1011B0Strip36.R
      ownCap1011B0Strip36.bRhoHiHi ownCap1011B0Strip36.bRhoLoHi ownCap1011B0Strip36.sRhoLo = some ⟨false, 2341573158148871381⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip36_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip36 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S36G0_head :
    checkSupportHGroupHeader ⟨837, 800⟩ ownCap1011B0S36G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S36G0B0_bds :
    computeSubcellBounds ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ⟨492370482039, 500000000000⟩ ⟨false, 2341573158148871381⟩
      ⟨800, 837⟩ ⟨1, 1⟩ ownCap1011B0S36G0B0 =
      some (⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩, ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩, ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩, ⟨⟨false, 67915975828499793⟩, ⟨false, 67915975828499793⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S36G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c
      ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 67915975828499793⟩, ⟨false, 67915975828499793⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S36G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1967610021568023⟩, ⟨false, 94376189743175823⟩), (⟨false, 2104209066139519⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S36G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c
      ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 67915975828499793⟩, ⟨false, 67915975828499793⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S36G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6177555913004497⟩, ⟨false, 34165297818867432⟩), (⟨false, 6013875557023449⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S36G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c
      ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 67915975828499793⟩, ⟨false, 67915975828499793⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S36G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3042954452695747⟩, ⟨false, 4585195693079915⟩), (⟨false, 2472085363102303⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S36G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c
      ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S36G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 148705988320782⟩, ⟨false, 82165441315789⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S36G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c
      ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S36G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 404846274166196⟩, ⟨false, 259503784211472⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S36G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c
      ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S36G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1578920818153955⟩, ⟨false, 1252237424124947⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S36G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c
      ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S36G0B0.highPanels =
      [some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3410696566467751⟩, ⟨false, 3032583769573365⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S36G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c
      ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S36G0B0.highPanels =
      [some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4604673204920796⟩, ⟨false, 4394443728812991⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S36G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c
      ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S36G0B0.highPanels =
      [some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3161983942737516⟩, ⟨false, 3131116812563270⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S36G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c
      ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S36G0B0.highPanels =
      [some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299520928570799⟩, ⟨false, 299501630595612⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S36G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ⟨492370482039, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨800, 837⟩ ⟨1, 1⟩ ownCap1011B0S36G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1967610021568023⟩, ⟨false, 94376189743175823⟩), (⟨false, 2104209066139519⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6177555913004497⟩, ⟨false, 34165297818867432⟩), (⟨false, 6013875557023449⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3042954452695747⟩, ⟨false, 4585195693079915⟩), (⟨false, 2472085363102303⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 148705988320782⟩, ⟨false, 82165441315789⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 404846274166196⟩, ⟨false, 259503784211472⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1578920818153955⟩, ⟨false, 1252237424124947⟩]⟩,
      some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3410696566467751⟩, ⟨false, 3032583769573365⟩]⟩,
      some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4604673204920796⟩, ⟨false, 4394443728812991⟩]⟩,
      some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3161983942737516⟩, ⟨false, 3131116812563270⟩]⟩,
      some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299520928570799⟩, ⟨false, 299501630595612⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S36G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ⟨492370482039, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2341573158148871381⟩ ⟨800, 837⟩ ⟨1, 1⟩ ownCap1011B0S36G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S36G0B0_bds ownCap1011B0Sl02_a0_eq ownCap1011B0Sl02_endN_eq ownCap1011B0Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 67915975828499793⟩, ⟨false, 67915975828499793⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S36G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S36G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 67915975828499793⟩, ⟨false, 67915975828499793⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S36G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S36G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 67915975828499793⟩, ⟨false, 67915975828499793⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S36G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S36G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 67915975828499793⟩, ⟨false, 67915975828499793⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S36G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S36G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S36G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S36G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S36G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S36G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S36G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S36G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S36G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S36G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S36G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S36G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S36G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S36G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S36G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ownCap1011B0S36G0B0.c ⟨⟨false, 2341573158148871381⟩, ⟨false, 2341573158148871381⟩⟩ ⟨⟨false, 1360308407219006287⟩, ⟨false, 1360308407219006287⟩⟩ ⟨⟨false, 4000775208291639⟩, ⟨false, 4000775208291639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S36G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S36G0B0_fin

private theorem ownCap1011B0S36G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨209, 200⟩ ⟨837, 800⟩ ⟨23, 10⟩ ⟨492370482039, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2341573158148871381⟩ ownCap1011B0S36G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S36G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S36G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S36G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip36_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip36 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip36_head ownCap1011B0Strip36_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S36G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S36G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip37_dbase :
    computeStripDBaseHi ownCap1011B0Strip37.rhoLo ownCap1011B0Strip37.rhoHi ownCap1011B0Strip37.R
      ownCap1011B0Strip37.bRhoHiHi ownCap1011B0Strip37.bRhoLoHi ownCap1011B0Strip37.sRhoLo = some ⟨false, 2342543855350655553⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip37_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip37 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S37G0_head :
    checkSupportHGroupHeader ⟨419, 400⟩ ownCap1011B0S37G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S37G0B0_bds :
    computeSubcellBounds ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ⟨98433290969, 100000000000⟩ ⟨false, 2342543855350655553⟩
      ⟨400, 419⟩ ⟨1, 1⟩ ownCap1011B0S37G0B0 =
      some (⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩, ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩, ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩, ⟨⟨false, 68839533840695982⟩, ⟨false, 68839533840695982⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S37G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c
      ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 68839533840695982⟩, ⟨false, 68839533840695982⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S37G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1991731642286399⟩, ⟨false, 94376189743175823⟩), (⟨false, 2130024146519712⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S37G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c
      ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 68839533840695982⟩, ⟨false, 68839533840695982⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S37G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6235937691607645⟩, ⟨false, 34165297818867432⟩), (⟨false, 6070996562451372⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S37G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c
      ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 68839533840695982⟩, ⟨false, 68839533840695982⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S37G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3065186375583814⟩, ⟨false, 4585195693079915⟩), (⟨false, 2490188381141700⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S37G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c
      ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S37G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 149560239760451⟩, ⟨false, 82664840391418⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S37G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c
      ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S37G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 416034477244816⟩, ⟨false, 266981428076251⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S37G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c
      ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S37G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1594995884766581⟩, ⟨false, 1266190669419979⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S37G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c
      ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S37G0B0.highPanels =
      [some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3433371534098759⟩, ⟨false, 3054690060079039⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S37G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c
      ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S37G0B0.highPanels =
      [some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4622939224250156⟩, ⟨false, 4413565450805495⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S37G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c
      ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S37G0B0.highPanels =
      [some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3167297034455899⟩, ⟨false, 3136890763707058⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S37G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c
      ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S37G0B0.highPanels =
      [some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299549304582107⟩, ⟨false, 299532839768683⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S37G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ⟨98433290969, 100000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨400, 419⟩ ⟨1, 1⟩ ownCap1011B0S37G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1991731642286399⟩, ⟨false, 94376189743175823⟩), (⟨false, 2130024146519712⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6235937691607645⟩, ⟨false, 34165297818867432⟩), (⟨false, 6070996562451372⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3065186375583814⟩, ⟨false, 4585195693079915⟩), (⟨false, 2490188381141700⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 149560239760451⟩, ⟨false, 82664840391418⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 416034477244816⟩, ⟨false, 266981428076251⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1594995884766581⟩, ⟨false, 1266190669419979⟩]⟩,
      some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3433371534098759⟩, ⟨false, 3054690060079039⟩]⟩,
      some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4622939224250156⟩, ⟨false, 4413565450805495⟩]⟩,
      some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3167297034455899⟩, ⟨false, 3136890763707058⟩]⟩,
      some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299549304582107⟩, ⟨false, 299532839768683⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S37G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ⟨98433290969, 100000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2342543855350655553⟩ ⟨400, 419⟩ ⟨1, 1⟩ ownCap1011B0S37G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S37G0B0_bds ownCap1011B0Sl02_a0_eq ownCap1011B0Sl02_endN_eq ownCap1011B0Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 68839533840695982⟩, ⟨false, 68839533840695982⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S37G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S37G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 68839533840695982⟩, ⟨false, 68839533840695982⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S37G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S37G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 68839533840695982⟩, ⟨false, 68839533840695982⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S37G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S37G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 68839533840695982⟩, ⟨false, 68839533840695982⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S37G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S37G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S37G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S37G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S37G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S37G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S37G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S37G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S37G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S37G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S37G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S37G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S37G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S37G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S37G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ownCap1011B0S37G0B0.c ⟨⟨false, 2342543855350655553⟩, ⟨false, 2342543855350655553⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324424055490⟩, ⟨false, 4110324424055490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S37G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S37G0B0_fin

private theorem ownCap1011B0S37G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨837, 800⟩ ⟨419, 400⟩ ⟨23, 10⟩ ⟨98433290969, 100000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2342543855350655553⟩ ownCap1011B0S37G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S37G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S37G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S37G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip37_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip37 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip37_head ownCap1011B0Strip37_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S37G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S37G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip38_dbase :
    computeStripDBaseHi ownCap1011B0Strip38.rhoLo ownCap1011B0Strip38.rhoHi ownCap1011B0Strip38.R
      ownCap1011B0Strip38.bRhoHiHi ownCap1011B0Strip38.bRhoLoHi ownCap1011B0Strip38.sRhoLo = some ⟨false, 2343514815163747124⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip38_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip38 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S38G0_head :
    checkSupportHGroupHeader ⟨839, 800⟩ ownCap1011B0S38G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S38G0B0_bds :
    computeSubcellBounds ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ⟨983925083081, 1000000000000⟩ ⟨false, 2343514815163747124⟩
      ⟨800, 839⟩ ⟨1, 1⟩ ownCap1011B0S38G0B0 =
      some (⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩, ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩, ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩, ⟨⟨false, 69751484602774107⟩, ⟨false, 69751484602774107⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S38G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c
      ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 69751484602774107⟩, ⟨false, 69751484602774107⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S38G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2015580536671948⟩, ⟨false, 94376189743175823⟩), (⟨false, 2155547146796917⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S38G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c
      ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 69751484602774107⟩, ⟨false, 69751484602774107⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S38G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6293819942180025⟩, ⟨false, 34165297818867432⟩), (⟨false, 6127626509079446⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S38G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c
      ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 69751484602774107⟩, ⟨false, 69751484602774107⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S38G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3087230127420220⟩, ⟨false, 4585195693079915⟩), (⟨false, 2508141894305526⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S38G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c
      ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S38G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 150420049059536⟩, ⟨false, 83167524917016⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S38G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c
      ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S38G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 427669743087105⟩, ⟨false, 274779777776704⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S38G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c
      ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S38G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1611176765826408⟩, ⟨false, 1280249314902202⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S38G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c
      ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S38G0B0.highPanels =
      [some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3456109779078281⟩, ⟨false, 3076872219795341⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S38G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c
      ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S38G0B0.highPanels =
      [some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4641184838553260⟩, ⟨false, 4432673168342653⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S38G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c
      ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S38G0B0.highPanels =
      [some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3172564317155433⟩, ⟨false, 3142615881156198⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S38G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c
      ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S38G0B0.highPanels =
      [some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299586596337850⟩, ⟨false, 299573842396727⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S38G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ⟨983925083081, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨800, 839⟩ ⟨1, 1⟩ ownCap1011B0S38G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2015580536671948⟩, ⟨false, 94376189743175823⟩), (⟨false, 2155547146796917⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6293819942180025⟩, ⟨false, 34165297818867432⟩), (⟨false, 6127626509079446⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3087230127420220⟩, ⟨false, 4585195693079915⟩), (⟨false, 2508141894305526⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 150420049059536⟩, ⟨false, 83167524917016⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 427669743087105⟩, ⟨false, 274779777776704⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1611176765826408⟩, ⟨false, 1280249314902202⟩]⟩,
      some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3456109779078281⟩, ⟨false, 3076872219795341⟩]⟩,
      some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4641184838553260⟩, ⟨false, 4432673168342653⟩]⟩,
      some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3172564317155433⟩, ⟨false, 3142615881156198⟩]⟩,
      some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299586596337850⟩, ⟨false, 299573842396727⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S38G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ⟨983925083081, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2343514815163747124⟩ ⟨800, 839⟩ ⟨1, 1⟩ ownCap1011B0S38G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S38G0B0_bds ownCap1011B0Sl02_a0_eq ownCap1011B0Sl02_endN_eq ownCap1011B0Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 69751484602774107⟩, ⟨false, 69751484602774107⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S38G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S38G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 69751484602774107⟩, ⟨false, 69751484602774107⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S38G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S38G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 69751484602774107⟩, ⟨false, 69751484602774107⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S38G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S38G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 69751484602774107⟩, ⟨false, 69751484602774107⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S38G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S38G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S38G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S38G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S38G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S38G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S38G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S38G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S38G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S38G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S38G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S38G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S38G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S38G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S38G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ownCap1011B0S38G0B0.c ⟨⟨false, 2343514815163747124⟩, ⟨false, 2343514815163747124⟩⟩ ⟨⟨false, 1371518510062906792⟩, ⟨false, 1371518510062906792⟩⟩ ⟨⟨false, 4219948699760023⟩, ⟨false, 4219948699760023⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S38G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S38G0B0_fin

private theorem ownCap1011B0S38G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨419, 400⟩ ⟨839, 800⟩ ⟨23, 10⟩ ⟨983925083081, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2343514815163747124⟩ ownCap1011B0S38G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S38G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S38G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S38G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip38_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip38 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip38_head ownCap1011B0Strip38_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S38G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S38G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip39_dbase :
    computeStripDBaseHi ownCap1011B0Strip39.rhoLo ownCap1011B0Strip39.rhoHi ownCap1011B0Strip39.R
      ownCap1011B0Strip39.bRhoHiHi ownCap1011B0Strip39.bRhoLoHi ownCap1011B0Strip39.sRhoLo = some ⟨false, 2344486037476312706⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip39_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip39 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S39G0_head :
    checkSupportHGroupHeader ⟨21, 20⟩ ownCap1011B0S39G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S39G0B0_bds :
    computeSubcellBounds ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ⟨491758742077, 500000000000⟩ ⟨false, 2344486037476312706⟩
      ⟨20, 21⟩ ⟨1, 1⟩ ownCap1011B0S39G0B0 =
      some (⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩, ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩, ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩, ⟨⟨false, 70652277776601868⟩, ⟨false, 70652277776601868⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S39G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c
      ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 70652277776601868⟩, ⟨false, 70652277776601868⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S39G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2039166326245053⟩, ⟨false, 94376189743175823⟩), (⟨false, 2180788378612577⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S39G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c
      ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 70652277776601868⟩, ⟨false, 70652277776601868⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S39G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6351216688560272⟩, ⟨false, 34165297818867432⟩), (⟨false, 6183779245584312⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S39G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c
      ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 70652277776601868⟩, ⟨false, 70652277776601868⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S39G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3109137957492167⟩, ⟨false, 4585195693079915⟩), (⟨false, 2525984870026713⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S39G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c
      ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S39G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 151285477262073⟩, ⟨false, 83673526415926⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S39G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c
      ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S39G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 433773785567729⟩, ⟨false, 285360390524515⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S39G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c
      ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S39G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1627463624022805⟩, ⟨false, 1294413645655493⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S39G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c
      ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S39G0B0.highPanels =
      [some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3478910800920323⟩, ⟨false, 3099129864504914⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S39G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c
      ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S39G0B0.highPanels =
      [some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4659409471335559⟩, ⟨false, 4451766226787558⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S39G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c
      ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S39G0B0.highPanels =
      [some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3177785640750331⟩, ⟨false, 3148291976034597⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S39G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c
      ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S39G0B0.highPanels =
      [some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299605054905701⟩, ⟨false, 299594144092886⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S39G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ⟨491758742077, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨20, 21⟩ ⟨1, 1⟩ ownCap1011B0S39G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2039166326245053⟩, ⟨false, 94376189743175823⟩), (⟨false, 2180788378612577⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6351216688560272⟩, ⟨false, 34165297818867432⟩), (⟨false, 6183779245584312⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3109137957492167⟩, ⟨false, 4585195693079915⟩), (⟨false, 2525984870026713⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 151285477262073⟩, ⟨false, 83673526415926⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 433773785567729⟩, ⟨false, 285360390524515⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1627463624022805⟩, ⟨false, 1294413645655493⟩]⟩,
      some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3478910800920323⟩, ⟨false, 3099129864504914⟩]⟩,
      some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4659409471335559⟩, ⟨false, 4451766226787558⟩]⟩,
      some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3177785640750331⟩, ⟨false, 3148291976034597⟩]⟩,
      some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299605054905701⟩, ⟨false, 299594144092886⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S39G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ⟨491758742077, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2344486037476312706⟩ ⟨20, 21⟩ ⟨1, 1⟩ ownCap1011B0S39G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S39G0B0_bds ownCap1011B0Sl02_a0_eq ownCap1011B0Sl02_endN_eq ownCap1011B0Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 70652277776601868⟩, ⟨false, 70652277776601868⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S39G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S39G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 70652277776601868⟩, ⟨false, 70652277776601868⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S39G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S39G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 70652277776601868⟩, ⟨false, 70652277776601868⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S39G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S39G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 70652277776601868⟩, ⟨false, 70652277776601868⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S39G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S39G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S39G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S39G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S39G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S39G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S39G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S39G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S39G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S39G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S39G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S39G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S39G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S39G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S39G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ownCap1011B0S39G0B0.c ⟨⟨false, 2344486037476312706⟩, ⟨false, 2344486037476312706⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648059365780⟩, ⟨false, 4329648059365780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S39G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S39G0B0_fin

private theorem ownCap1011B0S39G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨839, 800⟩ ⟨21, 20⟩ ⟨23, 10⟩ ⟨491758742077, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2344486037476312706⟩ ownCap1011B0S39G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S39G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S39G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S39G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip39_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip39 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip39_head ownCap1011B0Strip39_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S39G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S39G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip40_dbase :
    computeStripDBaseHi ownCap1011B0Strip40.rhoLo ownCap1011B0Strip40.rhoHi ownCap1011B0Strip40.R
      ownCap1011B0Strip40.bRhoHiHi ownCap1011B0Strip40.bRhoLoHi ownCap1011B0Strip40.sRhoLo = some ⟨false, 2345457522173060150⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip40_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip40 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S40G0_head :
    checkSupportHGroupHeader ⟨841, 800⟩ ownCap1011B0S40G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S40G0B0_bds :
    computeSubcellBounds ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ⟨983110112809, 1000000000000⟩ ⟨false, 2345457522173060150⟩
      ⟨800, 841⟩ ⟨1, 1⟩ ownCap1011B0S40G0B0 =
      some (⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩, ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩, ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩, ⟨⟨false, 71542335015128004⟩, ⟨false, 71542335015128004⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S40G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c
      ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 71542335015128004⟩, ⟨false, 71542335015128004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S40G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2062498085228540⟩, ⟨false, 94376189743175823⟩), (⟨false, 2205757566648057⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S40G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c
      ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 71542335015128004⟩, ⟨false, 71542335015128004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S40G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6408141317759041⟩, ⟨false, 34165297818867432⟩), (⟨false, 6239467989401268⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S40G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c
      ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 71542335015128004⟩, ⟨false, 71542335015128004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S40G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3130815865215386⟩, ⟨false, 4585195693079915⟩), (⟨false, 2543608213063281⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S40G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c
      ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S40G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 152156587013915⟩, ⟨false, 84182877171119⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S40G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c
      ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S40G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 437203203776718⟩, ⟨false, 287145761108598⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S40G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c
      ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S40G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1643856618082360⟩, ⟨false, 1308683943131479⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S40G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c
      ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S40G0B0.highPanels =
      [some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3501774151376351⟩, ⟨false, 3121462701427929⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S40G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c
      ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S40G0B0.highPanels =
      [some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4677612546632536⟩, ⟨false, 4470843971533334⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S40G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c
      ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S40G0B0.highPanels =
      [some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3182960857375457⟩, ⟨false, 3153918862063070⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S40G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c
      ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S40G0B0.highPanels =
      [some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299622065784208⟩, ⟨false, 299612853921550⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S40G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ⟨983110112809, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨800, 841⟩ ⟨1, 1⟩ ownCap1011B0S40G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2062498085228540⟩, ⟨false, 94376189743175823⟩), (⟨false, 2205757566648057⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6408141317759041⟩, ⟨false, 34165297818867432⟩), (⟨false, 6239467989401268⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3130815865215386⟩, ⟨false, 4585195693079915⟩), (⟨false, 2543608213063281⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 152156587013915⟩, ⟨false, 84182877171119⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 437203203776718⟩, ⟨false, 287145761108598⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1643856618082360⟩, ⟨false, 1308683943131479⟩]⟩,
      some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3501774151376351⟩, ⟨false, 3121462701427929⟩]⟩,
      some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4677612546632536⟩, ⟨false, 4470843971533334⟩]⟩,
      some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3182960857375457⟩, ⟨false, 3153918862063070⟩]⟩,
      some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299622065784208⟩, ⟨false, 299612853921550⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S40G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ⟨983110112809, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2345457522173060150⟩ ⟨800, 841⟩ ⟨1, 1⟩ ownCap1011B0S40G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S40G0B0_bds ownCap1011B0Sl02_a0_eq ownCap1011B0Sl02_endN_eq ownCap1011B0Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 71542335015128004⟩, ⟨false, 71542335015128004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S40G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S40G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 71542335015128004⟩, ⟨false, 71542335015128004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S40G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S40G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 71542335015128004⟩, ⟨false, 71542335015128004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S40G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S40G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 71542335015128004⟩, ⟨false, 71542335015128004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S40G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S40G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S40G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S40G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S40G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S40G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S40G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S40G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S40G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S40G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S40G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S40G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S40G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S40G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S40G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ownCap1011B0S40G0B0.c ⟨⟨false, 2345457522173060150⟩, ⟨false, 2345457522173060150⟩⟩ ⟨⟨false, 1382728612906807294⟩, ⟨false, 1382728612906807294⟩⟩ ⟨⟨false, 4439422527002116⟩, ⟨false, 4439422527002116⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S40G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S40G0B0_fin

private theorem ownCap1011B0S40G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨21, 20⟩ ⟨841, 800⟩ ⟨23, 10⟩ ⟨983110112809, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2345457522173060150⟩ ownCap1011B0S40G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S40G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S40G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S40G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip40_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip40 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip40_head ownCap1011B0Strip40_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S40G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S40G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip41_dbase :
    computeStripDBaseHi ownCap1011B0Strip41.rhoLo ownCap1011B0Strip41.rhoHi ownCap1011B0Strip41.R
      ownCap1011B0Strip41.bRhoHiHi ownCap1011B0Strip41.bRhoLoHi ownCap1011B0Strip41.sRhoLo = some ⟨false, 2346429269141003148⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip41_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip41 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S41G0_head :
    checkSupportHGroupHeader ⟨421, 400⟩ ownCap1011B0S41G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S41G0B0_bds :
    computeSubcellBounds ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ⟨245675742237, 250000000000⟩ ⟨false, 2346429269141003148⟩
      ⟨400, 421⟩ ⟨1, 1⟩ ownCap1011B0S41G0B0 =
      some (⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩, ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩, ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩, ⟨⟨false, 72422052339917409⟩, ⟨false, 72422052339917409⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S41G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c
      ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 72422052339917409⟩, ⟨false, 72422052339917409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S41G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2085584383126395⟩, ⟨false, 94376189743175823⟩), (⟨false, 2230463894320226⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S41G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c
      ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 72422052339917409⟩, ⟨false, 72422052339917409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S41G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6464606618676617⟩, ⟨false, 34165297818867432⟩), (⟨false, 6294705365058836⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S41G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c
      ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 72422052339917409⟩, ⟨false, 72422052339917409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S41G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3152290363577872⟩, ⟨false, 4585195693079915⟩), (⟨false, 2561107956066949⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S41G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c
      ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S41G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 153033442594129⟩, ⟨false, 84695610245090⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S41G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c
      ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S41G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 442239227393343⟩, ⟨false, 290143591729789⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S41G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c
      ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S41G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1660355902846700⟩, ⟨false, 1323060485203630⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S41G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c
      ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S41G0B0.highPanels =
      [some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3524699378577925⟩, ⟨false, 3143870195396549⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S41G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c
      ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S41G0B0.highPanels =
      [some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4695793489149914⟩, ⟨false, 4489905748157128⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S41G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c
      ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S41G0B0.highPanels =
      [some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3188089821422197⟩, ⟨false, 3159496355601021⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S41G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c
      ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S41G0B0.highPanels =
      [some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299637630605173⟩, ⟨false, 299629973585218⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S41G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ⟨245675742237, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨400, 421⟩ ⟨1, 1⟩ ownCap1011B0S41G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2085584383126395⟩, ⟨false, 94376189743175823⟩), (⟨false, 2230463894320226⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6464606618676617⟩, ⟨false, 34165297818867432⟩), (⟨false, 6294705365058836⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3152290363577872⟩, ⟨false, 4585195693079915⟩), (⟨false, 2561107956066949⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 153033442594129⟩, ⟨false, 84695610245090⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 442239227393343⟩, ⟨false, 290143591729789⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1660355902846700⟩, ⟨false, 1323060485203630⟩]⟩,
      some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3524699378577925⟩, ⟨false, 3143870195396549⟩]⟩,
      some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4695793489149914⟩, ⟨false, 4489905748157128⟩]⟩,
      some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3188089821422197⟩, ⟨false, 3159496355601021⟩]⟩,
      some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299637630605173⟩, ⟨false, 299629973585218⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S41G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ⟨245675742237, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2346429269141003148⟩ ⟨400, 421⟩ ⟨1, 1⟩ ownCap1011B0S41G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S41G0B0_bds ownCap1011B0Sl02_a0_eq ownCap1011B0Sl02_endN_eq ownCap1011B0Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 72422052339917409⟩, ⟨false, 72422052339917409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S41G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S41G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 72422052339917409⟩, ⟨false, 72422052339917409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S41G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S41G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 72422052339917409⟩, ⟨false, 72422052339917409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S41G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S41G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 72422052339917409⟩, ⟨false, 72422052339917409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S41G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S41G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S41G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S41G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S41G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S41G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S41G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S41G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S41G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S41G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S41G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S41G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S41G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S41G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S41G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ownCap1011B0S41G0B0.c ⟨⟨false, 2346429269141003148⟩, ⟨false, 2346429269141003148⟩⟩ ⟨⟨false, 1388333664328757546⟩, ⟨false, 1388333664328757546⟩⟩ ⟨⟨false, 4549272126652106⟩, ⟨false, 4549272126652106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S41G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S41G0B0_fin

private theorem ownCap1011B0S41G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨841, 800⟩ ⟨421, 400⟩ ⟨23, 10⟩ ⟨245675742237, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2346429269141003148⟩ ownCap1011B0S41G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S41G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S41G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S41G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip41_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip41 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip41_head ownCap1011B0Strip41_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S41G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S41G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip42_dbase :
    computeStripDBaseHi ownCap1011B0Strip42.rhoLo ownCap1011B0Strip42.rhoHi ownCap1011B0Strip42.R
      ownCap1011B0Strip42.bRhoHiHi ownCap1011B0Strip42.bRhoLoHi ownCap1011B0Strip42.sRhoLo = some ⟨false, 2348373549437377654⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip42_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip42 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S42G0_head :
    checkSupportHGroupHeader ⟨211, 200⟩ ownCap1011B0S42G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S42G0B0_bds :
    computeSubcellBounds ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ⟨196377872657, 200000000000⟩ ⟨false, 2348373549437377654⟩
      ⟨200, 211⟩ ⟨1, 1⟩ ownCap1011B0S42G0B0 =
      some (⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩, ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩, ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩, ⟨⟨false, 74151935720147895⟩, ⟨false, 74151935720147895⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S42G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c
      ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 74151935720147895⟩, ⟨false, 74151935720147895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S42G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2131270904883470⟩, ⟨false, 94376189743175823⟩), (⟨false, 2279353650178165⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S42G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c
      ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 74151935720147895⟩, ⟨false, 74151935720147895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S42G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6578193401742513⟩, ⟨false, 34165297818867432⟩), (⟨false, 6405765698505571⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S42G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c
      ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 74151935720147895⟩, ⟨false, 74151935720147895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S42G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3195883011778091⟩, ⟨false, 4585195693079915⟩), (⟨false, 2596590750194519⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S42G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c
      ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S42G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 154804656758522⟩, ⟨false, 85731359636302⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S42G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c
      ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S42G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 455569941986884⟩, ⟨false, 298579971896194⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S42G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c
      ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S42G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1693673944589978⟩, ⟨false, 1352133396758988⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S42G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c
      ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S42G0B0.highPanels =
      [some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3570733637473260⟩, ⟨false, 3188907494507532⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S42G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c
      ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S42G0B0.highPanels =
      [some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4732086677972949⟩, ⟨false, 4527978780261190⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S42G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c
      ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S42G0B0.highPanels =
      [some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3198208420587358⟩, ⟨false, 3170502443806616⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S42G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c
      ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S42G0B0.highPanels =
      [some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299664428928404⟩, ⟨false, 299659449626877⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S42G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ⟨196377872657, 200000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨200, 211⟩ ⟨1, 1⟩ ownCap1011B0S42G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2131270904883470⟩, ⟨false, 94376189743175823⟩), (⟨false, 2279353650178165⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6578193401742513⟩, ⟨false, 34165297818867432⟩), (⟨false, 6405765698505571⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3195883011778091⟩, ⟨false, 4585195693079915⟩), (⟨false, 2596590750194519⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 154804656758522⟩, ⟨false, 85731359636302⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 455569941986884⟩, ⟨false, 298579971896194⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨131469, 163840⟩, [⟨false, 1693673944589978⟩, ⟨false, 1352133396758988⟩]⟩,
      some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3570733637473260⟩, ⟨false, 3188907494507532⟩]⟩,
      some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4732086677972949⟩, ⟨false, 4527978780261190⟩]⟩,
      some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3198208420587358⟩, ⟨false, 3170502443806616⟩]⟩,
      some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299664428928404⟩, ⟨false, 299659449626877⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S42G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ⟨196377872657, 200000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2348373549437377654⟩ ⟨200, 211⟩ ⟨1, 1⟩ ownCap1011B0S42G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S42G0B0_bds ownCap1011B0Sl02_a0_eq ownCap1011B0Sl02_endN_eq ownCap1011B0Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 74151935720147895⟩, ⟨false, 74151935720147895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S42G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S42G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 74151935720147895⟩, ⟨false, 74151935720147895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S42G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S42G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 74151935720147895⟩, ⟨false, 74151935720147895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S42G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S42G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 74151935720147895⟩, ⟨false, 74151935720147895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S42G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S42G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S42G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S42G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S42G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S42G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S42G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S42G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S42G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S42G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S42G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S42G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S42G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S42G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S42G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ownCap1011B0S42G0B0.c ⟨⟨false, 2348373549437377654⟩, ⟨false, 2348373549437377654⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196817887415⟩, ⟨false, 4769196817887415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S42G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S42G0B0_fin

private theorem ownCap1011B0S42G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨421, 400⟩ ⟨211, 200⟩ ⟨23, 10⟩ ⟨196377872657, 200000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2348373549437377654⟩ ownCap1011B0S42G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S42G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S42G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S42G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip42_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip42 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip42_head ownCap1011B0Strip42_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S42G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S42G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip43_dbase :
    computeStripDBaseHi ownCap1011B0Strip43.rhoLo ownCap1011B0Strip43.rhoHi ownCap1011B0Strip43.R
      ownCap1011B0Strip43.bRhoHiHi ownCap1011B0Strip43.bRhoLoHi ownCap1011B0Strip43.sRhoLo = some ⟨false, 2350318877454628236⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip43_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip43 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S43G0_head :
    checkSupportHGroupHeader ⟨423, 400⟩ ownCap1011B0S43G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S43G0B0_bds :
    computeSubcellBounds ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ⟨7848613331, 8000000000⟩ ⟨false, 2350318877454628236⟩
      ⟨400, 423⟩ ⟨1, 1⟩ ownCap1011B0S43G0B0 =
      some (⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩, ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩, ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩, ⟨⟨false, 75844658967881899⟩, ⟨false, 75844658967881899⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S43G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c
      ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 75844658967881899⟩, ⟨false, 75844658967881899⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S43G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2175844420503157⟩, ⟨false, 94376189743175823⟩), (⟨false, 2327053984941755⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S43G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c
      ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 75844658967881899⟩, ⟨false, 75844658967881899⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S43G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6688056896181155⟩, ⟨false, 34165297818867432⟩), (⟨false, 6513227586471921⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S43G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c
      ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 75844658967881899⟩, ⟨false, 75844658967881899⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S43G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3237736796599935⟩, ⟨false, 4585195693079915⟩), (⟨false, 2630718924398119⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S43G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c
      ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S43G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 156599668004199⟩, ⟨false, 86781055530175⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S43G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c
      ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S43G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 471983105809811⟩, ⟨false, 309304029928263⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S43G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c
      ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S43G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨52349, 65536⟩, [⟨false, 1570694468125052⟩, ⟨false, 1249378110634245⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S43G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c
      ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S43G0B0.highPanels =
      [some ⟨⟨52349, 65536⟩, ⟨280833, 327680⟩, [⟨false, 3493192540614293⟩, ⟨false, 3106451067706337⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S43G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c
      ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S43G0B0.highPanels =
      [some ⟨⟨280833, 327680⟩, ⟨299921, 327680⟩, [⟨false, 4764518172187776⟩, ⟨false, 4547510070965299⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S43G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c
      ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S43G0B0.highPanels =
      [some ⟨⟨299921, 327680⟩, ⟨319009, 327680⟩, [⟨false, 3389148325359417⟩, ⟨false, 3356543652264504⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S43G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c
      ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S43G0B0.highPanels =
      [some ⟨⟨319009, 327680⟩, ⟨1023, 1024⟩, [⟨false, 402955568946697⟩, ⟨false, 402933052847404⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S43G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ⟨7848613331, 8000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨400, 423⟩ ⟨1, 1⟩ ownCap1011B0S43G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2175844420503157⟩, ⟨false, 94376189743175823⟩), (⟨false, 2327053984941755⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6688056896181155⟩, ⟨false, 34165297818867432⟩), (⟨false, 6513227586471921⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3237736796599935⟩, ⟨false, 4585195693079915⟩), (⟨false, 2630718924398119⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 156599668004199⟩, ⟨false, 86781055530175⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 471983105809811⟩, ⟨false, 309304029928263⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨52349, 65536⟩, [⟨false, 1570694468125052⟩, ⟨false, 1249378110634245⟩]⟩,
      some ⟨⟨52349, 65536⟩, ⟨280833, 327680⟩, [⟨false, 3493192540614293⟩, ⟨false, 3106451067706337⟩]⟩,
      some ⟨⟨280833, 327680⟩, ⟨299921, 327680⟩, [⟨false, 4764518172187776⟩, ⟨false, 4547510070965299⟩]⟩,
      some ⟨⟨299921, 327680⟩, ⟨319009, 327680⟩, [⟨false, 3389148325359417⟩, ⟨false, 3356543652264504⟩]⟩,
      some ⟨⟨319009, 327680⟩, ⟨1023, 1024⟩, [⟨false, 402955568946697⟩, ⟨false, 402933052847404⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S43G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ⟨7848613331, 8000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2350318877454628236⟩ ⟨400, 423⟩ ⟨1, 1⟩ ownCap1011B0S43G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S43G0B0_bds ownCap1011B0Sl02_a0_eq ownCap1011B0Sl02_endN_eq ownCap1011B0Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 75844658967881899⟩, ⟨false, 75844658967881899⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S43G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S43G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 75844658967881899⟩, ⟨false, 75844658967881899⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S43G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S43G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 75844658967881899⟩, ⟨false, 75844658967881899⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S43G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S43G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 75844658967881899⟩, ⟨false, 75844658967881899⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S43G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S43G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S43G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S43G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S43G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S43G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S43G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S43G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S43G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S43G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S43G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S43G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S43G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S43G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S43G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ownCap1011B0S43G0B0.c ⟨⟨false, 2350318877454628236⟩, ⟨false, 2350318877454628236⟩⟩ ⟨⟨false, 1410753870016558553⟩, ⟨false, 1410753870016558553⟩⟩ ⟨⟨false, 4989422324910068⟩, ⟨false, 4989422324910068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S43G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S43G0B0_fin

private theorem ownCap1011B0S43G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨211, 200⟩ ⟨423, 400⟩ ⟨23, 10⟩ ⟨7848613331, 8000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2350318877454628236⟩ ownCap1011B0S43G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S43G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S43G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S43G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip43_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip43 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip43_head ownCap1011B0Strip43_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S43G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S43G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip44_dbase :
    computeStripDBaseHi ownCap1011B0Strip44.rhoLo ownCap1011B0Strip44.rhoHi ownCap1011B0Strip44.R
      ownCap1011B0Strip44.bRhoHiHi ownCap1011B0Strip44.bRhoLoHi ownCap1011B0Strip44.sRhoLo = some ⟨false, 2352265252284252748⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip44_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip44 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S44G0_head :
    checkSupportHGroupHeader ⟨53, 50⟩ ownCap1011B0S44G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S44G0B0_bds :
    computeSubcellBounds ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ⟨98026487743, 100000000000⟩ ⟨false, 2352265252284252748⟩
      ⟨50, 53⟩ ⟨1, 1⟩ ownCap1011B0S44G0B0 =
      some (⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩, ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩, ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩, ⟨⟨false, 77502658370606328⟩, ⟨false, 77502658370606328⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S44G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c
      ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 77502658370606328⟩, ⟨false, 77502658370606328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S44G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2219582035356366⟩, ⟨false, 94376189743175823⟩), (⟨false, 2373859257665831⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S44G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c
      ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 77502658370606328⟩, ⟨false, 77502658370606328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S44G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6796309038131724⟩, ⟨false, 34165297818867432⟩), (⟨false, 6619106916191148⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S44G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c
      ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 77502658370606328⟩, ⟨false, 77502658370606328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S44G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3279110075068123⟩, ⟨false, 4585195693079915⟩), (⟨false, 2664435879420628⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S44G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c
      ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S44G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 158419053041624⟩, ⟨false, 87844992817574⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S44G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c
      ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S44G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 490770247353090⟩, ⟨false, 321775151829241⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S44G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c
      ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S44G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨52349, 65536⟩, [⟨false, 1602275681260637⟩, ⟨false, 1276901759278148⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S44G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c
      ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S44G0B0.highPanels =
      [some ⟨⟨52349, 65536⟩, ⟨280833, 327680⟩, [⟨false, 3539390425183186⟩, ⟨false, 3151512902239693⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S44G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c
      ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S44G0B0.highPanels =
      [some ⟨⟨280833, 327680⟩, ⟨299921, 327680⟩, [⟨false, 4802044270363299⟩, ⟨false, 4586806144479769⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S44G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c
      ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S44G0B0.highPanels =
      [some ⟨⟨299921, 327680⟩, ⟨319009, 327680⟩, [⟨false, 3400324099424739⟩, ⟨false, 3368691035206687⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S44G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c
      ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S44G0B0.highPanels =
      [some ⟨⟨319009, 327680⟩, ⟨1023, 1024⟩, [⟨false, 403032506247264⟩, ⟨false, 403017657094541⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S44G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ⟨98026487743, 100000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨50, 53⟩ ⟨1, 1⟩ ownCap1011B0S44G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2219582035356366⟩, ⟨false, 94376189743175823⟩), (⟨false, 2373859257665831⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6796309038131724⟩, ⟨false, 34165297818867432⟩), (⟨false, 6619106916191148⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3279110075068123⟩, ⟨false, 4585195693079915⟩), (⟨false, 2664435879420628⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 158419053041624⟩, ⟨false, 87844992817574⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 490770247353090⟩, ⟨false, 321775151829241⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨52349, 65536⟩, [⟨false, 1602275681260637⟩, ⟨false, 1276901759278148⟩]⟩,
      some ⟨⟨52349, 65536⟩, ⟨280833, 327680⟩, [⟨false, 3539390425183186⟩, ⟨false, 3151512902239693⟩]⟩,
      some ⟨⟨280833, 327680⟩, ⟨299921, 327680⟩, [⟨false, 4802044270363299⟩, ⟨false, 4586806144479769⟩]⟩,
      some ⟨⟨299921, 327680⟩, ⟨319009, 327680⟩, [⟨false, 3400324099424739⟩, ⟨false, 3368691035206687⟩]⟩,
      some ⟨⟨319009, 327680⟩, ⟨1023, 1024⟩, [⟨false, 403032506247264⟩, ⟨false, 403017657094541⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S44G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ⟨98026487743, 100000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2352265252284252748⟩ ⟨50, 53⟩ ⟨1, 1⟩ ownCap1011B0S44G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S44G0B0_bds ownCap1011B0Sl02_a0_eq ownCap1011B0Sl02_endN_eq ownCap1011B0Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 77502658370606328⟩, ⟨false, 77502658370606328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S44G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S44G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 77502658370606328⟩, ⟨false, 77502658370606328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S44G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S44G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 77502658370606328⟩, ⟨false, 77502658370606328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S44G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S44G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 77502658370606328⟩, ⟨false, 77502658370606328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S44G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S44G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S44G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S44G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S44G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S44G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S44G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S44G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S44G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S44G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S44G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S44G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S44G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S44G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S44G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ownCap1011B0S44G0B0.c ⟨⟨false, 2352265252284252748⟩, ⟨false, 2352265252284252748⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948839109582⟩, ⟨false, 5209948839109582⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S44G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S44G0B0_fin

private theorem ownCap1011B0S44G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨423, 400⟩ ⟨53, 50⟩ ⟨23, 10⟩ ⟨98026487743, 100000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2352265252284252748⟩ ownCap1011B0S44G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S44G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S44G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S44G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip44_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip44 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip44_head ownCap1011B0Strip44_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S44G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S44G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen
