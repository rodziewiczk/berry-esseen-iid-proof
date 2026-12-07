module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 11)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl11_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl11_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl11_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip11_dbase :
    computeStripDBaseHi supCol3N5Strip11.rhoLo supCol3N5Strip11.rhoHi supCol3N5Strip11.R
      supCol3N5Strip11.bRhoHiHi supCol3N5Strip11.bRhoLoHi supCol3N5Strip11.sRhoLo = some ⟨false, 2470426571927764914⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip11_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip11 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S11G0_head :
    checkSupportHGroupHeader ⟨387, 320⟩ supCol3N5S11G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S11G0B0_bds :
    computeSubcellBounds ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩ ⟨false, 2470426571927764914⟩
      ⟨82687, 100000⟩ ⟨182687, 200000⟩ supCol3N5S11G0B0 =
      some (⟨⟨false, 2447433299194460830⟩, ⟨false, 2447433299194460830⟩⟩, ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩, ⟨⟨false, 16072678986161506⟩, ⟨false, 16072678986161506⟩⟩, ⟨⟨false, 136126915926969327⟩, ⟨false, 136126915926969327⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G0B0.c
      ⟨⟨false, 2447433299194460830⟩, ⟨false, 2447433299194460830⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 16072678986161506⟩, ⟨false, 16072678986161506⟩⟩ ⟨⟨false, 136126915926969327⟩, ⟨false, 136126915926969327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 30284805409529861⟩, ⟨false, 191491891084664979⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G0B0.c
      ⟨⟨false, 2447433299194460830⟩, ⟨false, 2447433299194460830⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 16072678986161506⟩, ⟨false, 16072678986161506⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 8072493306407394⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G0B0.c
      ⟨⟨false, 2447433299194460830⟩, ⟨false, 2447433299194460830⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 16072678986161506⟩, ⟨false, 16072678986161506⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S11G0B0.highPanels =
      [some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 21193761307094636⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨82687, 100000⟩ ⟨182687, 200000⟩ supCol3N5S11G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 30284805409529861⟩, ⟨false, 191491891084664979⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 8072493306407394⟩]⟩,
      some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 21193761307094636⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S11G0B0_ok :
    checkSupportSubcellSpec [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2470426571927764914⟩ ⟨82687, 100000⟩ ⟨182687, 200000⟩ supCol3N5S11G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S11G0B0_bds supCol3N5Sl11_a0_eq supCol3N5Sl11_endN_eq supCol3N5Sl11_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G0B0.c ⟨⟨false, 2447433299194460830⟩, ⟨false, 2447433299194460830⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 16072678986161506⟩, ⟨false, 16072678986161506⟩⟩ ⟨⟨false, 136126915926969327⟩, ⟨false, 136126915926969327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S11G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G0B0.c ⟨⟨false, 2447433299194460830⟩, ⟨false, 2447433299194460830⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 16072678986161506⟩, ⟨false, 16072678986161506⟩⟩ ⟨⟨false, 136126915926969327⟩, ⟨false, 136126915926969327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S11G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G0B0.c ⟨⟨false, 2447433299194460830⟩, ⟨false, 2447433299194460830⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 16072678986161506⟩, ⟨false, 16072678986161506⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G0B0.highPanels)) (congrArg₂ List.append supCol3N5S11G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G0B0.c ⟨⟨false, 2447433299194460830⟩, ⟨false, 2447433299194460830⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 16072678986161506⟩, ⟨false, 16072678986161506⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S11G0B0.highPanels)) (congrArg₂ List.append supCol3N5S11G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G0B0.c ⟨⟨false, 2447433299194460830⟩, ⟨false, 2447433299194460830⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 16072678986161506⟩, ⟨false, 16072678986161506⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S11G0B0.highPanels))) = []))))))
    supCol3N5S11G0B0_fin

private theorem supCol3N5S11G0_ok :
    checkSupportHGroupSpec [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2470426571927764914⟩ supCol3N5S11G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S11G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S11G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S11G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S11G1_head :
    checkSupportHGroupHeader ⟨387, 320⟩ supCol3N5S11G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S11G1B0_bds :
    computeSubcellBounds ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩ ⟨false, 2470426571927764914⟩
      ⟨182687, 200000⟩ ⟨748061, 800000⟩ supCol3N5S11G1B0 =
      some (⟨⟨false, 2450713737727224297⟩, ⟨false, 2450713737727224297⟩⟩, ⟨⟨false, 2159976422931980400⟩, ⟨false, 2159976422931980400⟩⟩, ⟨⟨false, 12570463904797451⟩, ⟨false, 12570463904797451⟩⟩, ⟨⟨false, 120385871923266553⟩, ⟨false, 120385871923266553⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B0.c
      ⟨⟨false, 2450713737727224297⟩, ⟨false, 2450713737727224297⟩⟩ ⟨⟨false, 2159976422931980400⟩, ⟨false, 2159976422931980400⟩⟩ ⟨⟨false, 12570463904797451⟩, ⟨false, 12570463904797451⟩⟩ ⟨⟨false, 120385871923266553⟩, ⟨false, 120385871923266553⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 27862356824521006⟩, ⟨false, 196037478755071987⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B0.c
      ⟨⟨false, 2450713737727224297⟩, ⟨false, 2450713737727224297⟩⟩ ⟨⟨false, 2159976422931980400⟩, ⟨false, 2159976422931980400⟩⟩ ⟨⟨false, 12570463904797451⟩, ⟨false, 12570463904797451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6077, 7168⟩, [⟨false, 17647885776769729⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B0.c
      ⟨⟨false, 2450713737727224297⟩, ⟨false, 2450713737727224297⟩⟩ ⟨⟨false, 2159976422931980400⟩, ⟨false, 2159976422931980400⟩⟩ ⟨⟨false, 12570463904797451⟩, ⟨false, 12570463904797451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S11G1B0.highPanels =
      [some ⟨⟨6077, 7168⟩, ⟨1023, 1024⟩, [⟨false, 9402697437799219⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182687, 200000⟩ ⟨748061, 800000⟩ supCol3N5S11G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 27862356824521006⟩, ⟨false, 196037478755071987⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6077, 7168⟩, [⟨false, 17647885776769729⟩]⟩,
      some ⟨⟨6077, 7168⟩, ⟨1023, 1024⟩, [⟨false, 9402697437799219⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S11G1B0_ok :
    checkSupportSubcellSpec [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2470426571927764914⟩ ⟨182687, 200000⟩ ⟨748061, 800000⟩ supCol3N5S11G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S11G1B0_bds supCol3N5Sl11_a0_eq supCol3N5Sl11_endN_eq supCol3N5Sl11_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B0.c ⟨⟨false, 2450713737727224297⟩, ⟨false, 2450713737727224297⟩⟩ ⟨⟨false, 2159976422931980400⟩, ⟨false, 2159976422931980400⟩⟩ ⟨⟨false, 12570463904797451⟩, ⟨false, 12570463904797451⟩⟩ ⟨⟨false, 120385871923266553⟩, ⟨false, 120385871923266553⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S11G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B0.c ⟨⟨false, 2450713737727224297⟩, ⟨false, 2450713737727224297⟩⟩ ⟨⟨false, 2159976422931980400⟩, ⟨false, 2159976422931980400⟩⟩ ⟨⟨false, 12570463904797451⟩, ⟨false, 12570463904797451⟩⟩ ⟨⟨false, 120385871923266553⟩, ⟨false, 120385871923266553⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S11G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B0.c ⟨⟨false, 2450713737727224297⟩, ⟨false, 2450713737727224297⟩⟩ ⟨⟨false, 2159976422931980400⟩, ⟨false, 2159976422931980400⟩⟩ ⟨⟨false, 12570463904797451⟩, ⟨false, 12570463904797451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G1B0.highPanels)) (congrArg₂ List.append supCol3N5S11G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B0.c ⟨⟨false, 2450713737727224297⟩, ⟨false, 2450713737727224297⟩⟩ ⟨⟨false, 2159976422931980400⟩, ⟨false, 2159976422931980400⟩⟩ ⟨⟨false, 12570463904797451⟩, ⟨false, 12570463904797451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S11G1B0.highPanels)) (congrArg₂ List.append supCol3N5S11G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B0.c ⟨⟨false, 2450713737727224297⟩, ⟨false, 2450713737727224297⟩⟩ ⟨⟨false, 2159976422931980400⟩, ⟨false, 2159976422931980400⟩⟩ ⟨⟨false, 12570463904797451⟩, ⟨false, 12570463904797451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S11G1B0.highPanels))) = []))))))
    supCol3N5S11G1B0_fin

private theorem supCol3N5S11G1B1_bds :
    computeSubcellBounds ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩ ⟨false, 2470426571927764914⟩
      ⟨182687, 200000⟩ ⟨748061, 800000⟩ supCol3N5S11G1B1 =
      some (⟨⟨false, 2468428042608095072⟩, ⟨false, 2468428042608095072⟩⟩, ⟨⟨false, 2113708906954157113⟩, ⟨false, 2113708906954157113⟩⟩, ⟨⟨false, 15406915973340001⟩, ⟨false, 15406915973340001⟩⟩, ⟨⟨false, 133277772885558147⟩, ⟨false, 133277772885558147⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B1.c
      ⟨⟨false, 2468428042608095072⟩, ⟨false, 2468428042608095072⟩⟩ ⟨⟨false, 2113708906954157113⟩, ⟨false, 2113708906954157113⟩⟩ ⟨⟨false, 15406915973340001⟩, ⟨false, 15406915973340001⟩⟩ ⟨⟨false, 133277772885558147⟩, ⟨false, 133277772885558147⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29000755195572455⟩, ⟨false, 192760063811567928⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B1.c
      ⟨⟨false, 2468428042608095072⟩, ⟨false, 2468428042608095072⟩⟩ ⟨⟨false, 2113708906954157113⟩, ⟨false, 2113708906954157113⟩⟩ ⟨⟨false, 15406915973340001⟩, ⟨false, 15406915973340001⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G1B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 7729206870460647⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B1.c
      ⟨⟨false, 2468428042608095072⟩, ⟨false, 2468428042608095072⟩⟩ ⟨⟨false, 2113708906954157113⟩, ⟨false, 2113708906954157113⟩⟩ ⟨⟨false, 15406915973340001⟩, ⟨false, 15406915973340001⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S11G1B1.highPanels =
      [some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 21175627824370426⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182687, 200000⟩ ⟨748061, 800000⟩ supCol3N5S11G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29000755195572455⟩, ⟨false, 192760063811567928⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 7729206870460647⟩]⟩,
      some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 21175627824370426⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S11G1B1_ok :
    checkSupportSubcellSpec [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2470426571927764914⟩ ⟨182687, 200000⟩ ⟨748061, 800000⟩ supCol3N5S11G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S11G1B1_bds supCol3N5Sl11_a0_eq supCol3N5Sl11_endN_eq supCol3N5Sl11_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B1.c ⟨⟨false, 2468428042608095072⟩, ⟨false, 2468428042608095072⟩⟩ ⟨⟨false, 2113708906954157113⟩, ⟨false, 2113708906954157113⟩⟩ ⟨⟨false, 15406915973340001⟩, ⟨false, 15406915973340001⟩⟩ ⟨⟨false, 133277772885558147⟩, ⟨false, 133277772885558147⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S11G1B1_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B1.c ⟨⟨false, 2468428042608095072⟩, ⟨false, 2468428042608095072⟩⟩ ⟨⟨false, 2113708906954157113⟩, ⟨false, 2113708906954157113⟩⟩ ⟨⟨false, 15406915973340001⟩, ⟨false, 15406915973340001⟩⟩ ⟨⟨false, 133277772885558147⟩, ⟨false, 133277772885558147⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S11G1B1.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B1.c ⟨⟨false, 2468428042608095072⟩, ⟨false, 2468428042608095072⟩⟩ ⟨⟨false, 2113708906954157113⟩, ⟨false, 2113708906954157113⟩⟩ ⟨⟨false, 15406915973340001⟩, ⟨false, 15406915973340001⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G1B1.highPanels)) (congrArg₂ List.append supCol3N5S11G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B1.c ⟨⟨false, 2468428042608095072⟩, ⟨false, 2468428042608095072⟩⟩ ⟨⟨false, 2113708906954157113⟩, ⟨false, 2113708906954157113⟩⟩ ⟨⟨false, 15406915973340001⟩, ⟨false, 15406915973340001⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S11G1B1.highPanels)) (congrArg₂ List.append supCol3N5S11G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B1.c ⟨⟨false, 2468428042608095072⟩, ⟨false, 2468428042608095072⟩⟩ ⟨⟨false, 2113708906954157113⟩, ⟨false, 2113708906954157113⟩⟩ ⟨⟨false, 15406915973340001⟩, ⟨false, 15406915973340001⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S11G1B1.highPanels))) = []))))))
    supCol3N5S11G1B1_fin

private theorem supCol3N5S11G1B2_bds :
    computeSubcellBounds ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩ ⟨false, 2470426571927764914⟩
      ⟨182687, 200000⟩ ⟨748061, 800000⟩ supCol3N5S11G1B2 =
      some (⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩, ⟨⟨false, 2028288007148879943⟩, ⟨false, 2028288007148879943⟩⟩, ⟨⟨false, 17184914459007936⟩, ⟨false, 17184914459007936⟩⟩, ⟨⟨false, 140758152284758944⟩, ⟨false, 140758152284758944⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B2.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2028288007148879943⟩, ⟨false, 2028288007148879943⟩⟩ ⟨⟨false, 17184914459007936⟩, ⟨false, 17184914459007936⟩⟩ ⟨⟨false, 140758152284758944⟩, ⟨false, 140758152284758944⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17264743507906424⟩, ⟨false, 183683228272943116⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B2.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2028288007148879943⟩, ⟨false, 2028288007148879943⟩⟩ ⟨⟨false, 17184914459007936⟩, ⟨false, 17184914459007936⟩⟩ ⟨⟨false, 140758152284758944⟩, ⟨false, 140758152284758944⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S11G1B2.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11394004225093411⟩, ⟨false, 13391934783739867⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B2.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2028288007148879943⟩, ⟨false, 2028288007148879943⟩⟩ ⟨⟨false, 17184914459007936⟩, ⟨false, 17184914459007936⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G1B2.highPanels =
      [some ⟨⟨37, 100⟩, ⟨357, 512⟩, [⟨false, 5879370813722464⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B2.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2028288007148879943⟩, ⟨false, 2028288007148879943⟩⟩ ⟨⟨false, 17184914459007936⟩, ⟨false, 17184914459007936⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S11G1B2.highPanels =
      [some ⟨⟨357, 512⟩, ⟨1023, 1024⟩, [⟨false, 19103580465289241⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182687, 200000⟩ ⟨748061, 800000⟩ supCol3N5S11G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17264743507906424⟩, ⟨false, 183683228272943116⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11394004225093411⟩, ⟨false, 13391934783739867⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨357, 512⟩, [⟨false, 5879370813722464⟩]⟩,
      some ⟨⟨357, 512⟩, ⟨1023, 1024⟩, [⟨false, 19103580465289241⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S11G1B2_ok :
    checkSupportSubcellSpec [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2470426571927764914⟩ ⟨182687, 200000⟩ ⟨748061, 800000⟩ supCol3N5S11G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S11G1B2_bds supCol3N5Sl11_a0_eq supCol3N5Sl11_endN_eq supCol3N5Sl11_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B2.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2028288007148879943⟩, ⟨false, 2028288007148879943⟩⟩ ⟨⟨false, 17184914459007936⟩, ⟨false, 17184914459007936⟩⟩ ⟨⟨false, 140758152284758944⟩, ⟨false, 140758152284758944⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S11G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B2.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2028288007148879943⟩, ⟨false, 2028288007148879943⟩⟩ ⟨⟨false, 17184914459007936⟩, ⟨false, 17184914459007936⟩⟩ ⟨⟨false, 140758152284758944⟩, ⟨false, 140758152284758944⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S11G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S11G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B2.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2028288007148879943⟩, ⟨false, 2028288007148879943⟩⟩ ⟨⟨false, 17184914459007936⟩, ⟨false, 17184914459007936⟩⟩ ⟨⟨false, 140758152284758944⟩, ⟨false, 140758152284758944⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S11G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B2.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2028288007148879943⟩, ⟨false, 2028288007148879943⟩⟩ ⟨⟨false, 17184914459007936⟩, ⟨false, 17184914459007936⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G1B2.highPanels)) (congrArg₂ List.append supCol3N5S11G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B2.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2028288007148879943⟩, ⟨false, 2028288007148879943⟩⟩ ⟨⟨false, 17184914459007936⟩, ⟨false, 17184914459007936⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S11G1B2.highPanels)) (congrArg₂ List.append supCol3N5S11G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B2.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2028288007148879943⟩, ⟨false, 2028288007148879943⟩⟩ ⟨⟨false, 17184914459007936⟩, ⟨false, 17184914459007936⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S11G1B2.highPanels))) = []))))))
    supCol3N5S11G1B2_fin

private theorem supCol3N5S11G1B3_bds :
    computeSubcellBounds ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩ ⟨false, 2470426571927764914⟩
      ⟨182687, 200000⟩ ⟨748061, 800000⟩ supCol3N5S11G1B3 =
      some (⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩, ⟨⟨false, 1946960150564073190⟩, ⟨false, 1946960150564073190⟩⟩, ⟨⟨false, 18154008253459662⟩, ⟨false, 18154008253459662⟩⟩, ⟨⟨false, 144672549262891721⟩, ⟨false, 144672549262891721⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B3_low0 :
    evalSupportLowChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B3.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1946960150564073190⟩, ⟨false, 1946960150564073190⟩⟩ ⟨⟨false, 18154008253459662⟩, ⟨false, 18154008253459662⟩⟩ ⟨⟨false, 144672549262891721⟩, ⟨false, 144672549262891721⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨607, 2560⟩, [(⟨false, 14847228042516393⟩, ⟨false, 177964806236930799⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B3_low1 :
    evalSupportLowChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B3.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1946960150564073190⟩, ⟨false, 1946960150564073190⟩⟩ ⟨⟨false, 18154008253459662⟩, ⟨false, 18154008253459662⟩⟩ ⟨⟨false, 144672549262891721⟩, ⟨false, 144672549262891721⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S11G1B3.lowPanels =
      [some ⟨⟨607, 2560⟩, ⟨37, 100⟩, [(⟨false, 14224443662073298⟩, ⟨false, 19097565624858451⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B3_high0 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B3.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1946960150564073190⟩, ⟨false, 1946960150564073190⟩⟩ ⟨⟨false, 18154008253459662⟩, ⟨false, 18154008253459662⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G1B3.highPanels =
      [some ⟨⟨37, 100⟩, ⟨335, 512⟩, [⟨false, 4569888885822681⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B3_high1 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B3.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1946960150564073190⟩, ⟨false, 1946960150564073190⟩⟩ ⟨⟨false, 18154008253459662⟩, ⟨false, 18154008253459662⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S11G1B3.highPanels =
      [some ⟨⟨335, 512⟩, ⟨1023, 1024⟩, [⟨false, 20163885815489326⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182687, 200000⟩ ⟨748061, 800000⟩ supCol3N5S11G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨607, 2560⟩, [(⟨false, 14847228042516393⟩, ⟨false, 177964806236930799⟩)]⟩,
      some ⟨⟨607, 2560⟩, ⟨37, 100⟩, [(⟨false, 14224443662073298⟩, ⟨false, 19097565624858451⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨335, 512⟩, [⟨false, 4569888885822681⟩]⟩,
      some ⟨⟨335, 512⟩, ⟨1023, 1024⟩, [⟨false, 20163885815489326⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S11G1B3_ok :
    checkSupportSubcellSpec [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2470426571927764914⟩ ⟨182687, 200000⟩ ⟨748061, 800000⟩ supCol3N5S11G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S11G1B3_bds supCol3N5Sl11_a0_eq supCol3N5Sl11_endN_eq supCol3N5Sl11_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B3.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1946960150564073190⟩, ⟨false, 1946960150564073190⟩⟩ ⟨⟨false, 18154008253459662⟩, ⟨false, 18154008253459662⟩⟩ ⟨⟨false, 144672549262891721⟩, ⟨false, 144672549262891721⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S11G1B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B3.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1946960150564073190⟩, ⟨false, 1946960150564073190⟩⟩ ⟨⟨false, 18154008253459662⟩, ⟨false, 18154008253459662⟩⟩ ⟨⟨false, 144672549262891721⟩, ⟨false, 144672549262891721⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S11G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S11G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B3.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1946960150564073190⟩, ⟨false, 1946960150564073190⟩⟩ ⟨⟨false, 18154008253459662⟩, ⟨false, 18154008253459662⟩⟩ ⟨⟨false, 144672549262891721⟩, ⟨false, 144672549262891721⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S11G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B3.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1946960150564073190⟩, ⟨false, 1946960150564073190⟩⟩ ⟨⟨false, 18154008253459662⟩, ⟨false, 18154008253459662⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G1B3.highPanels)) (congrArg₂ List.append supCol3N5S11G1B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B3.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1946960150564073190⟩, ⟨false, 1946960150564073190⟩⟩ ⟨⟨false, 18154008253459662⟩, ⟨false, 18154008253459662⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S11G1B3.highPanels)) (congrArg₂ List.append supCol3N5S11G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B3.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1946960150564073190⟩, ⟨false, 1946960150564073190⟩⟩ ⟨⟨false, 18154008253459662⟩, ⟨false, 18154008253459662⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S11G1B3.highPanels))) = []))))))
    supCol3N5S11G1B3_fin

private theorem supCol3N5S11G1B4_bds :
    computeSubcellBounds ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩ ⟨false, 2470426571927764914⟩
      ⟨182687, 200000⟩ ⟨748061, 800000⟩ supCol3N5S11G1B4 =
      some (⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩, ⟨⟨false, 1910731844801795120⟩, ⟨false, 1910731844801795120⟩⟩, ⟨⟨false, 18939697960213451⟩, ⟨false, 18939697960213451⟩⟩, ⟨⟨false, 147770041175769193⟩, ⟨false, 147770041175769193⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B4_low0 :
    evalSupportLowChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B4.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1910731844801795120⟩, ⟨false, 1910731844801795120⟩⟩ ⟨⟨false, 18939697960213451⟩, ⟨false, 18939697960213451⟩⟩ ⟨⟨false, 147770041175769193⟩, ⟨false, 147770041175769193⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4644183901995457⟩, ⟨false, 135468563796698126⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B4_low1 :
    evalSupportLowChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B4.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1910731844801795120⟩, ⟨false, 1910731844801795120⟩⟩ ⟨⟨false, 18939697960213451⟩, ⟨false, 18939697960213451⟩⟩ ⟨⟨false, 147770041175769193⟩, ⟨false, 147770041175769193⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S11G1B4.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 19989335327804892⟩, ⟨false, 57538743088168286⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B4_low2 :
    evalSupportLowChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B4.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1910731844801795120⟩, ⟨false, 1910731844801795120⟩⟩ ⟨⟨false, 18939697960213451⟩, ⟨false, 18939697960213451⟩⟩ ⟨⟨false, 147770041175769193⟩, ⟨false, 147770041175769193⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S11G1B4.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3958899621911708⟩, ⟨false, 3482256044461317⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B4_high0 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B4.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1910731844801795120⟩, ⟨false, 1910731844801795120⟩⟩ ⟨⟨false, 18939697960213451⟩, ⟨false, 18939697960213451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G1B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 4260750172921111⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B4_high1 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B4.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1910731844801795120⟩, ⟨false, 1910731844801795120⟩⟩ ⟨⟨false, 18939697960213451⟩, ⟨false, 18939697960213451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S11G1B4.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨9361, 12288⟩, [⟨false, 4742927276532545⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B4_high2 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B4.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1910731844801795120⟩, ⟨false, 1910731844801795120⟩⟩ ⟨⟨false, 18939697960213451⟩, ⟨false, 18939697960213451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S11G1B4.highPanels =
      [some ⟨⟨9361, 12288⟩, ⟨1023, 1024⟩, [⟨false, 16069013170230352⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G1B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182687, 200000⟩ ⟨748061, 800000⟩ supCol3N5S11G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4644183901995457⟩, ⟨false, 135468563796698126⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 19989335327804892⟩, ⟨false, 57538743088168286⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3958899621911708⟩, ⟨false, 3482256044461317⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 4260750172921111⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨9361, 12288⟩, [⟨false, 4742927276532545⟩]⟩,
      some ⟨⟨9361, 12288⟩, ⟨1023, 1024⟩, [⟨false, 16069013170230352⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S11G1B4_ok :
    checkSupportSubcellSpec [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2470426571927764914⟩ ⟨182687, 200000⟩ ⟨748061, 800000⟩ supCol3N5S11G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S11G1B4_bds supCol3N5Sl11_a0_eq supCol3N5Sl11_endN_eq supCol3N5Sl11_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B4.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1910731844801795120⟩, ⟨false, 1910731844801795120⟩⟩ ⟨⟨false, 18939697960213451⟩, ⟨false, 18939697960213451⟩⟩ ⟨⟨false, 147770041175769193⟩, ⟨false, 147770041175769193⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S11G1B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B4.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1910731844801795120⟩, ⟨false, 1910731844801795120⟩⟩ ⟨⟨false, 18939697960213451⟩, ⟨false, 18939697960213451⟩⟩ ⟨⟨false, 147770041175769193⟩, ⟨false, 147770041175769193⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S11G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S11G1B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B4.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1910731844801795120⟩, ⟨false, 1910731844801795120⟩⟩ ⟨⟨false, 18939697960213451⟩, ⟨false, 18939697960213451⟩⟩ ⟨⟨false, 147770041175769193⟩, ⟨false, 147770041175769193⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S11G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S11G1B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B4.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1910731844801795120⟩, ⟨false, 1910731844801795120⟩⟩ ⟨⟨false, 18939697960213451⟩, ⟨false, 18939697960213451⟩⟩ ⟨⟨false, 147770041175769193⟩, ⟨false, 147770041175769193⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S11G1B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B4.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1910731844801795120⟩, ⟨false, 1910731844801795120⟩⟩ ⟨⟨false, 18939697960213451⟩, ⟨false, 18939697960213451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G1B4.highPanels)) (congrArg₂ List.append supCol3N5S11G1B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B4.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1910731844801795120⟩, ⟨false, 1910731844801795120⟩⟩ ⟨⟨false, 18939697960213451⟩, ⟨false, 18939697960213451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S11G1B4.highPanels)) (congrArg₂ List.append supCol3N5S11G1B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B4.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1910731844801795120⟩, ⟨false, 1910731844801795120⟩⟩ ⟨⟨false, 18939697960213451⟩, ⟨false, 18939697960213451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S11G1B4.highPanels)) (congrArg₂ List.append supCol3N5S11G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G1B4.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 1910731844801795120⟩, ⟨false, 1910731844801795120⟩⟩ ⟨⟨false, 18939697960213451⟩, ⟨false, 18939697960213451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S11G1B4.highPanels))) = []))))))))
    supCol3N5S11G1B4_fin

private theorem supCol3N5S11G1_ok :
    checkSupportHGroupSpec [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2470426571927764914⟩ supCol3N5S11G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S11G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S11G1B0, supCol3N5S11G1B1, supCol3N5S11G1B2, supCol3N5S11G1B3, supCol3N5S11G1B4] at hsc
  cases hsc with
  | head => exact supCol3N5S11G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S11G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S11G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S11G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S11G1B4_ok
          | tail _ hsc =>
            nomatch hsc

private theorem supCol3N5S11G2_head :
    checkSupportHGroupHeader ⟨387, 320⟩ supCol3N5S11G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S11G2B0_bds :
    computeSubcellBounds ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩ ⟨false, 2470426571927764914⟩
      ⟨748061, 800000⟩ ⟨382687, 400000⟩ supCol3N5S11G2B0 =
      some (⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩, ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩, ⟨⟨false, 18838106394889249⟩, ⟨false, 18838106394889249⟩⟩, ⟨⟨false, 147373192842998346⟩, ⟨false, 147373192842998346⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G2B0.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 18838106394889249⟩, ⟨false, 18838106394889249⟩⟩ ⟨⟨false, 147373192842998346⟩, ⟨false, 147373192842998346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1901, 12800⟩, [(⟨false, 4954998993206166⟩, ⟨false, 137882283849065344⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G2B0_low1 :
    evalSupportLowChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G2B0.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 18838106394889249⟩, ⟨false, 18838106394889249⟩⟩ ⟨⟨false, 147373192842998346⟩, ⟨false, 147373192842998346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S11G2B0.lowPanels =
      [some ⟨⟨1901, 12800⟩, ⟨4169, 12800⟩, [(⟨false, 20518248125168860⟩, ⟨false, 56021176073097879⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G2B0_low2 :
    evalSupportLowChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G2B0.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 18838106394889249⟩, ⟨false, 18838106394889249⟩⟩ ⟨⟨false, 147373192842998346⟩, ⟨false, 147373192842998346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S11G2B0.lowPanels =
      [some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 3837148915727924⟩, ⟨false, 3118576909102317⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G2B0.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 18838106394889249⟩, ⟨false, 18838106394889249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G2B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨719, 1200⟩, [⟨false, 3767355895595792⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G2B0.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 18838106394889249⟩, ⟨false, 18838106394889249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S11G2B0.highPanels =
      [some ⟨⟨719, 1200⟩, ⟨5571, 7168⟩, [⟨false, 5667088489586908⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G2B0_high2 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G2B0.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 18838106394889249⟩, ⟨false, 18838106394889249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S11G2B0.highPanels =
      [some ⟨⟨5571, 7168⟩, ⟨1023, 1024⟩, [⟨false, 15101968218351826⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨748061, 800000⟩ ⟨382687, 400000⟩ supCol3N5S11G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1901, 12800⟩, [(⟨false, 4954998993206166⟩, ⟨false, 137882283849065344⟩)]⟩,
      some ⟨⟨1901, 12800⟩, ⟨4169, 12800⟩, [(⟨false, 20518248125168860⟩, ⟨false, 56021176073097879⟩)]⟩,
      some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 3837148915727924⟩, ⟨false, 3118576909102317⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨719, 1200⟩, [⟨false, 3767355895595792⟩]⟩,
      some ⟨⟨719, 1200⟩, ⟨5571, 7168⟩, [⟨false, 5667088489586908⟩]⟩,
      some ⟨⟨5571, 7168⟩, ⟨1023, 1024⟩, [⟨false, 15101968218351826⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S11G2B0_ok :
    checkSupportSubcellSpec [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2470426571927764914⟩ ⟨748061, 800000⟩ ⟨382687, 400000⟩ supCol3N5S11G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S11G2B0_bds supCol3N5Sl11_a0_eq supCol3N5Sl11_endN_eq supCol3N5Sl11_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G2B0.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 18838106394889249⟩, ⟨false, 18838106394889249⟩⟩ ⟨⟨false, 147373192842998346⟩, ⟨false, 147373192842998346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S11G2B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G2B0.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 18838106394889249⟩, ⟨false, 18838106394889249⟩⟩ ⟨⟨false, 147373192842998346⟩, ⟨false, 147373192842998346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S11G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S11G2B0_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G2B0.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 18838106394889249⟩, ⟨false, 18838106394889249⟩⟩ ⟨⟨false, 147373192842998346⟩, ⟨false, 147373192842998346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S11G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S11G2B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G2B0.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 18838106394889249⟩, ⟨false, 18838106394889249⟩⟩ ⟨⟨false, 147373192842998346⟩, ⟨false, 147373192842998346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S11G2B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G2B0.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 18838106394889249⟩, ⟨false, 18838106394889249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G2B0.highPanels)) (congrArg₂ List.append supCol3N5S11G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G2B0.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 18838106394889249⟩, ⟨false, 18838106394889249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S11G2B0.highPanels)) (congrArg₂ List.append supCol3N5S11G2B0_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G2B0.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 18838106394889249⟩, ⟨false, 18838106394889249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S11G2B0.highPanels)) (congrArg₂ List.append supCol3N5S11G2B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G2B0.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 18838106394889249⟩, ⟨false, 18838106394889249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S11G2B0.highPanels))) = []))))))))
    supCol3N5S11G2B0_fin

private theorem supCol3N5S11G2_ok :
    checkSupportHGroupSpec [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2470426571927764914⟩ supCol3N5S11G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S11G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S11G2B0] at hsc
  cases hsc with
  | head => exact supCol3N5S11G2B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S11G3_head :
    checkSupportHGroupHeader ⟨387, 320⟩ supCol3N5S11G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S11G3B0_bds :
    computeSubcellBounds ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩ ⟨false, 2470426571927764914⟩
      ⟨382687, 400000⟩ ⟨1, 1⟩ supCol3N5S11G3B0 =
      some (⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩, ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩, ⟨⟨false, 17526953411618333⟩, ⟨false, 17526953411618333⟩⟩, ⟨⟨false, 142152036561201326⟩, ⟨false, 142152036561201326⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G3B0_low0 :
    evalSupportLowChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G3B0.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 17526953411618333⟩, ⟨false, 17526953411618333⟩⟩ ⟨⟨false, 142152036561201326⟩, ⟨false, 142152036561201326⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17424223357157494⟩, ⟨false, 183683228272943116⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G3B0_low1 :
    evalSupportLowChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G3B0.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 17526953411618333⟩, ⟨false, 17526953411618333⟩⟩ ⟨⟨false, 142152036561201326⟩, ⟨false, 142152036561201326⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S11G3B0.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11504751172215014⟩, ⟨false, 13391934783739867⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G3B0_high0 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G3B0.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 17526953411618333⟩, ⟨false, 17526953411618333⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S11G3B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨337, 512⟩, [⟨false, 4772432993879975⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G3B0_high1 :
    evalSupportHighChunk16 [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G3B0.c
      ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 17526953411618333⟩, ⟨false, 17526953411618333⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S11G3B0.highPanels =
      [some ⟨⟨337, 512⟩, ⟨1023, 1024⟩, [⟨false, 20092880660286136⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S11G3B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨382687, 400000⟩ ⟨1, 1⟩ supCol3N5S11G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17424223357157494⟩, ⟨false, 183683228272943116⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11504751172215014⟩, ⟨false, 13391934783739867⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨337, 512⟩, [⟨false, 4772432993879975⟩]⟩,
      some ⟨⟨337, 512⟩, ⟨1023, 1024⟩, [⟨false, 20092880660286136⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S11G3B0_ok :
    checkSupportSubcellSpec [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2470426571927764914⟩ ⟨382687, 400000⟩ ⟨1, 1⟩ supCol3N5S11G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S11G3B0_bds supCol3N5Sl11_a0_eq supCol3N5Sl11_endN_eq supCol3N5Sl11_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G3B0.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 17526953411618333⟩, ⟨false, 17526953411618333⟩⟩ ⟨⟨false, 142152036561201326⟩, ⟨false, 142152036561201326⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S11G3B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G3B0.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 17526953411618333⟩, ⟨false, 17526953411618333⟩⟩ ⟨⟨false, 142152036561201326⟩, ⟨false, 142152036561201326⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S11G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S11G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G3B0.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 17526953411618333⟩, ⟨false, 17526953411618333⟩⟩ ⟨⟨false, 142152036561201326⟩, ⟨false, 142152036561201326⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S11G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G3B0.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 17526953411618333⟩, ⟨false, 17526953411618333⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S11G3B0.highPanels)) (congrArg₂ List.append supCol3N5S11G3B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G3B0.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 17526953411618333⟩, ⟨false, 17526953411618333⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S11G3B0.highPanels)) (congrArg₂ List.append supCol3N5S11G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ supCol3N5S11G3B0.c ⟨⟨false, 2470426571927764914⟩, ⟨false, 2470426571927764914⟩⟩ ⟨⟨false, 2162099731300614486⟩, ⟨false, 2162099731300614486⟩⟩ ⟨⟨false, 17526953411618333⟩, ⟨false, 17526953411618333⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S11G3B0.highPanels))) = []))))))
    supCol3N5S11G3B0_fin

private theorem supCol3N5S11G3_ok :
    checkSupportHGroupSpec [5] ⟨1547, 1280⟩ ⟨387, 320⟩ ⟨13, 5⟩ ⟨233344621, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2470426571927764914⟩ supCol3N5S11G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S11G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S11G3B0] at hsc
  cases hsc with
  | head => exact supCol3N5S11G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip11_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip11 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip11_head supCol3N5Strip11_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S11G0, supCol3N5S11G1, supCol3N5S11G2, supCol3N5S11G3] at hgrp
  cases hgrp with
  | head => exact supCol3N5S11G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S11G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S11G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N5S11G3_ok
        | tail _ hgrp =>
          nomatch hgrp

end BerryEsseen
