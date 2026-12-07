module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 08)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl08_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl08_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl08_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip08_dbase :
    computeStripDBaseHi supCol3N5Strip08.rhoLo supCol3N5Strip08.rhoHi supCol3N5Strip08.R
      supCol3N5Strip08.bRhoHiHi supCol3N5Strip08.bRhoLoHi supCol3N5Strip08.sRhoLo = some ⟨false, 2467917674077316852⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip08_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip08 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G0_head :
    checkSupportHGroupHeader ⟨193, 160⟩ supCol3N5S08G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G0B0_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨82901, 100000⟩ ⟨182901, 200000⟩ supCol3N5S08G0B0 =
      some (⟨⟨false, 2445064045502493759⟩, ⟨false, 2445064045502493759⟩⟩, ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩, ⟨⟨false, 15795556868789355⟩, ⟨false, 15795556868789355⟩⟩, ⟨⟨false, 134948275984792188⟩, ⟨false, 134948275984792188⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G0B0.c
      ⟨⟨false, 2445064045502493759⟩, ⟨false, 2445064045502493759⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 15795556868789355⟩, ⟨false, 15795556868789355⟩⟩ ⟨⟨false, 134948275984792188⟩, ⟨false, 134948275984792188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29627602912254988⟩, ⟨false, 191455487039586964⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G0B0.c
      ⟨⟨false, 2445064045502493759⟩, ⟨false, 2445064045502493759⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 15795556868789355⟩, ⟨false, 15795556868789355⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 7965990831548921⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G0B0.c
      ⟨⟨false, 2445064045502493759⟩, ⟨false, 2445064045502493759⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 15795556868789355⟩, ⟨false, 15795556868789355⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G0B0.highPanels =
      [some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 21036703714910218⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨82901, 100000⟩ ⟨182901, 200000⟩ supCol3N5S08G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29627602912254988⟩, ⟨false, 191455487039586964⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 7965990831548921⟩]⟩,
      some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 21036703714910218⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G0B0_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨82901, 100000⟩ ⟨182901, 200000⟩ supCol3N5S08G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G0B0_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G0B0.c ⟨⟨false, 2445064045502493759⟩, ⟨false, 2445064045502493759⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 15795556868789355⟩, ⟨false, 15795556868789355⟩⟩ ⟨⟨false, 134948275984792188⟩, ⟨false, 134948275984792188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S08G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G0B0.c ⟨⟨false, 2445064045502493759⟩, ⟨false, 2445064045502493759⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 15795556868789355⟩, ⟨false, 15795556868789355⟩⟩ ⟨⟨false, 134948275984792188⟩, ⟨false, 134948275984792188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S08G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G0B0.c ⟨⟨false, 2445064045502493759⟩, ⟨false, 2445064045502493759⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 15795556868789355⟩, ⟨false, 15795556868789355⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G0B0.highPanels)) (congrArg₂ List.append supCol3N5S08G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G0B0.c ⟨⟨false, 2445064045502493759⟩, ⟨false, 2445064045502493759⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 15795556868789355⟩, ⟨false, 15795556868789355⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G0B0.highPanels)) (congrArg₂ List.append supCol3N5S08G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G0B0.c ⟨⟨false, 2445064045502493759⟩, ⟨false, 2445064045502493759⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 15795556868789355⟩, ⟨false, 15795556868789355⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G0B0.highPanels))) = []))))))
    supCol3N5S08G0B0_fin

private theorem supCol3N5S08G0_ok :
    checkSupportHGroupSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ supCol3N5S08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S08G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S08G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S08G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S08G1_head :
    checkSupportHGroupHeader ⟨193, 160⟩ supCol3N5S08G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G1B0_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B0 =
      some (⟨⟨false, 2448703989153808320⟩, ⟨false, 2448703989153808320⟩⟩, ⟨⟨false, 2145377806904512410⟩, ⟨false, 2145377806904512410⟩⟩, ⟨⟨false, 12352902754680860⟩, ⟨false, 12352902754680860⟩⟩, ⟨⟨false, 119339545961046466⟩, ⟨false, 119339545961046466⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B0.c
      ⟨⟨false, 2448703989153808320⟩, ⟨false, 2448703989153808320⟩⟩ ⟨⟨false, 2145377806904512410⟩, ⟨false, 2145377806904512410⟩⟩ ⟨⟨false, 12352902754680860⟩, ⟨false, 12352902754680860⟩⟩ ⟨⟨false, 119339545961046466⟩, ⟨false, 119339545961046466⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28518390578132195⟩, ⟨false, 192020466466163018⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B0.c
      ⟨⟨false, 2448703989153808320⟩, ⟨false, 2448703989153808320⟩⟩ ⟨⟨false, 2145377806904512410⟩, ⟨false, 2145377806904512410⟩⟩ ⟨⟨false, 12352902754680860⟩, ⟨false, 12352902754680860⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17700457318427683⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B0.c
      ⟨⟨false, 2448703989153808320⟩, ⟨false, 2448703989153808320⟩⟩ ⟨⟨false, 2145377806904512410⟩, ⟨false, 2145377806904512410⟩⟩ ⟨⟨false, 12352902754680860⟩, ⟨false, 12352902754680860⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G1B0.highPanels =
      [some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11516122765498568⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28518390578132195⟩, ⟨false, 192020466466163018⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17700457318427683⟩]⟩,
      some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11516122765498568⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G1B0_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G1B0_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B0.c ⟨⟨false, 2448703989153808320⟩, ⟨false, 2448703989153808320⟩⟩ ⟨⟨false, 2145377806904512410⟩, ⟨false, 2145377806904512410⟩⟩ ⟨⟨false, 12352902754680860⟩, ⟨false, 12352902754680860⟩⟩ ⟨⟨false, 119339545961046466⟩, ⟨false, 119339545961046466⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S08G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B0.c ⟨⟨false, 2448703989153808320⟩, ⟨false, 2448703989153808320⟩⟩ ⟨⟨false, 2145377806904512410⟩, ⟨false, 2145377806904512410⟩⟩ ⟨⟨false, 12352902754680860⟩, ⟨false, 12352902754680860⟩⟩ ⟨⟨false, 119339545961046466⟩, ⟨false, 119339545961046466⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S08G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B0.c ⟨⟨false, 2448703989153808320⟩, ⟨false, 2448703989153808320⟩⟩ ⟨⟨false, 2145377806904512410⟩, ⟨false, 2145377806904512410⟩⟩ ⟨⟨false, 12352902754680860⟩, ⟨false, 12352902754680860⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G1B0.highPanels)) (congrArg₂ List.append supCol3N5S08G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B0.c ⟨⟨false, 2448703989153808320⟩, ⟨false, 2448703989153808320⟩⟩ ⟨⟨false, 2145377806904512410⟩, ⟨false, 2145377806904512410⟩⟩ ⟨⟨false, 12352902754680860⟩, ⟨false, 12352902754680860⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G1B0.highPanels)) (congrArg₂ List.append supCol3N5S08G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B0.c ⟨⟨false, 2448703989153808320⟩, ⟨false, 2448703989153808320⟩⟩ ⟨⟨false, 2145377806904512410⟩, ⟨false, 2145377806904512410⟩⟩ ⟨⟨false, 12352902754680860⟩, ⟨false, 12352902754680860⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G1B0.highPanels))) = []))))))
    supCol3N5S08G1B0_fin

private theorem supCol3N5S08G1B1_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B1 =
      some (⟨⟨false, 2466159339983922143⟩, ⟨false, 2466159339983922143⟩⟩, ⟨⟨false, 2099281014978966074⟩, ⟨false, 2099281014978966074⟩⟩, ⟨⟨false, 15144564210993673⟩, ⟨false, 15144564210993673⟩⟩, ⟨⟨false, 132138161621667160⟩, ⟨false, 132138161621667160⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B1.c
      ⟨⟨false, 2466159339983922143⟩, ⟨false, 2466159339983922143⟩⟩ ⟨⟨false, 2099281014978966074⟩, ⟨false, 2099281014978966074⟩⟩ ⟨⟨false, 15144564210993673⟩, ⟨false, 15144564210993673⟩⟩ ⟨⟨false, 132138161621667160⟩, ⟨false, 132138161621667160⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 28438177466969729⟩, ⟨false, 192715388280862752⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B1.c
      ⟨⟨false, 2466159339983922143⟩, ⟨false, 2466159339983922143⟩⟩ ⟨⟨false, 2099281014978966074⟩, ⟨false, 2099281014978966074⟩⟩ ⟨⟨false, 15144564210993673⟩, ⟨false, 15144564210993673⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G1B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 7709883900129031⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B1.c
      ⟨⟨false, 2466159339983922143⟩, ⟨false, 2466159339983922143⟩⟩ ⟨⟨false, 2099281014978966074⟩, ⟨false, 2099281014978966074⟩⟩ ⟨⟨false, 15144564210993673⟩, ⟨false, 15144564210993673⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G1B1.highPanels =
      [some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 21031675627651693⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 28438177466969729⟩, ⟨false, 192715388280862752⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 7709883900129031⟩]⟩,
      some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 21031675627651693⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G1B1_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G1B1_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B1.c ⟨⟨false, 2466159339983922143⟩, ⟨false, 2466159339983922143⟩⟩ ⟨⟨false, 2099281014978966074⟩, ⟨false, 2099281014978966074⟩⟩ ⟨⟨false, 15144564210993673⟩, ⟨false, 15144564210993673⟩⟩ ⟨⟨false, 132138161621667160⟩, ⟨false, 132138161621667160⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S08G1B1_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B1.c ⟨⟨false, 2466159339983922143⟩, ⟨false, 2466159339983922143⟩⟩ ⟨⟨false, 2099281014978966074⟩, ⟨false, 2099281014978966074⟩⟩ ⟨⟨false, 15144564210993673⟩, ⟨false, 15144564210993673⟩⟩ ⟨⟨false, 132138161621667160⟩, ⟨false, 132138161621667160⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S08G1B1.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B1.c ⟨⟨false, 2466159339983922143⟩, ⟨false, 2466159339983922143⟩⟩ ⟨⟨false, 2099281014978966074⟩, ⟨false, 2099281014978966074⟩⟩ ⟨⟨false, 15144564210993673⟩, ⟨false, 15144564210993673⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G1B1.highPanels)) (congrArg₂ List.append supCol3N5S08G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B1.c ⟨⟨false, 2466159339983922143⟩, ⟨false, 2466159339983922143⟩⟩ ⟨⟨false, 2099281014978966074⟩, ⟨false, 2099281014978966074⟩⟩ ⟨⟨false, 15144564210993673⟩, ⟨false, 15144564210993673⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G1B1.highPanels)) (congrArg₂ List.append supCol3N5S08G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B1.c ⟨⟨false, 2466159339983922143⟩, ⟨false, 2466159339983922143⟩⟩ ⟨⟨false, 2099281014978966074⟩, ⟨false, 2099281014978966074⟩⟩ ⟨⟨false, 15144564210993673⟩, ⟨false, 15144564210993673⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G1B1.highPanels))) = []))))))
    supCol3N5S08G1B1_fin

private theorem supCol3N5S08G1B2_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B2 =
      some (⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩, ⟨⟨false, 2014619879858537167⟩, ⟨false, 2014619879858537167⟩⟩, ⟨⟨false, 16895504658658994⟩, ⟨false, 16895504658658994⟩⟩, ⟨⟨false, 139567871131407317⟩, ⟨false, 139567871131407317⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B2.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2014619879858537167⟩, ⟨false, 2014619879858537167⟩⟩ ⟨⟨false, 16895504658658994⟩, ⟨false, 16895504658658994⟩⟩ ⟨⟨false, 139567871131407317⟩, ⟨false, 139567871131407317⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17095526411138832⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B2.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2014619879858537167⟩, ⟨false, 2014619879858537167⟩⟩ ⟨⟨false, 16895504658658994⟩, ⟨false, 16895504658658994⟩⟩ ⟨⟨false, 139567871131407317⟩, ⟨false, 139567871131407317⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G1B2.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11514766890133891⟩, ⟨false, 13182634654383478⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B2.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2014619879858537167⟩, ⟨false, 2014619879858537167⟩⟩ ⟨⟨false, 16895504658658994⟩, ⟨false, 16895504658658994⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G1B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7624444271881412⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B2.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2014619879858537167⟩, ⟨false, 2014619879858537167⟩⟩ ⟨⟨false, 16895504658658994⟩, ⟨false, 16895504658658994⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G1B2.highPanels =
      [some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21248037099793787⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17095526411138832⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11514766890133891⟩, ⟨false, 13182634654383478⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7624444271881412⟩]⟩,
      some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21248037099793787⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G1B2_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G1B2_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B2.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2014619879858537167⟩, ⟨false, 2014619879858537167⟩⟩ ⟨⟨false, 16895504658658994⟩, ⟨false, 16895504658658994⟩⟩ ⟨⟨false, 139567871131407317⟩, ⟨false, 139567871131407317⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S08G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B2.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2014619879858537167⟩, ⟨false, 2014619879858537167⟩⟩ ⟨⟨false, 16895504658658994⟩, ⟨false, 16895504658658994⟩⟩ ⟨⟨false, 139567871131407317⟩, ⟨false, 139567871131407317⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S08G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B2.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2014619879858537167⟩, ⟨false, 2014619879858537167⟩⟩ ⟨⟨false, 16895504658658994⟩, ⟨false, 16895504658658994⟩⟩ ⟨⟨false, 139567871131407317⟩, ⟨false, 139567871131407317⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B2.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2014619879858537167⟩, ⟨false, 2014619879858537167⟩⟩ ⟨⟨false, 16895504658658994⟩, ⟨false, 16895504658658994⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G1B2.highPanels)) (congrArg₂ List.append supCol3N5S08G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B2.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2014619879858537167⟩, ⟨false, 2014619879858537167⟩⟩ ⟨⟨false, 16895504658658994⟩, ⟨false, 16895504658658994⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G1B2.highPanels)) (congrArg₂ List.append supCol3N5S08G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B2.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2014619879858537167⟩, ⟨false, 2014619879858537167⟩⟩ ⟨⟨false, 16895504658658994⟩, ⟨false, 16895504658658994⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G1B2.highPanels))) = []))))))
    supCol3N5S08G1B2_fin

private theorem supCol3N5S08G1B3_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B3 =
      some (⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩, ⟨⟨false, 1934394675296613599⟩, ⟨false, 1934394675296613599⟩⟩, ⟨⟨false, 17850211950421447⟩, ⟨false, 17850211950421447⟩⟩, ⟨⟨false, 143456938554504973⟩, ⟨false, 143456938554504973⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B3_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B3.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1934394675296613599⟩, ⟨false, 1934394675296613599⟩⟩ ⟨⟨false, 17850211950421447⟩, ⟨false, 17850211950421447⟩⟩ ⟨⟨false, 143456938554504973⟩, ⟨false, 143456938554504973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14702924113924256⟩, ⟨false, 173746568465170902⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B3_low1 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B3.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1934394675296613599⟩, ⟨false, 1934394675296613599⟩⟩ ⟨⟨false, 17850211950421447⟩, ⟨false, 17850211950421447⟩⟩ ⟨⟨false, 143456938554504973⟩, ⟨false, 143456938554504973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G1B3.lowPanels =
      [some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 14118731205506153⟩, ⟨false, 18774509989465148⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B3_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B3.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1934394675296613599⟩, ⟨false, 1934394675296613599⟩⟩ ⟨⟨false, 17850211950421447⟩, ⟨false, 17850211950421447⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G1B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨163, 256⟩, [⟨false, 4521273591667712⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B3_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B3.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1934394675296613599⟩, ⟨false, 1934394675296613599⟩⟩ ⟨⟨false, 17850211950421447⟩, ⟨false, 17850211950421447⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G1B3.highPanels =
      [some ⟨⟨163, 256⟩, ⟨1023, 1024⟩, [⟨false, 24124176844128227⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14702924113924256⟩, ⟨false, 173746568465170902⟩)]⟩,
      some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 14118731205506153⟩, ⟨false, 18774509989465148⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨163, 256⟩, [⟨false, 4521273591667712⟩]⟩,
      some ⟨⟨163, 256⟩, ⟨1023, 1024⟩, [⟨false, 24124176844128227⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G1B3_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G1B3_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B3.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1934394675296613599⟩, ⟨false, 1934394675296613599⟩⟩ ⟨⟨false, 17850211950421447⟩, ⟨false, 17850211950421447⟩⟩ ⟨⟨false, 143456938554504973⟩, ⟨false, 143456938554504973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S08G1B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B3.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1934394675296613599⟩, ⟨false, 1934394675296613599⟩⟩ ⟨⟨false, 17850211950421447⟩, ⟨false, 17850211950421447⟩⟩ ⟨⟨false, 143456938554504973⟩, ⟨false, 143456938554504973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S08G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B3.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1934394675296613599⟩, ⟨false, 1934394675296613599⟩⟩ ⟨⟨false, 17850211950421447⟩, ⟨false, 17850211950421447⟩⟩ ⟨⟨false, 143456938554504973⟩, ⟨false, 143456938554504973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B3.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1934394675296613599⟩, ⟨false, 1934394675296613599⟩⟩ ⟨⟨false, 17850211950421447⟩, ⟨false, 17850211950421447⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G1B3.highPanels)) (congrArg₂ List.append supCol3N5S08G1B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B3.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1934394675296613599⟩, ⟨false, 1934394675296613599⟩⟩ ⟨⟨false, 17850211950421447⟩, ⟨false, 17850211950421447⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G1B3.highPanels)) (congrArg₂ List.append supCol3N5S08G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B3.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1934394675296613599⟩, ⟨false, 1934394675296613599⟩⟩ ⟨⟨false, 17850211950421447⟩, ⟨false, 17850211950421447⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G1B3.highPanels))) = []))))))
    supCol3N5S08G1B3_fin

private theorem supCol3N5S08G1B4_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B4 =
      some (⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩, ⟨⟨false, 1883661372845187077⟩, ⟨false, 1883661372845187077⟩⟩, ⟨⟨false, 18345999785606472⟩, ⟨false, 18345999785606472⟩⟩, ⟨⟨false, 145435544748655945⟩, ⟨false, 145435544748655945⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B4_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B4.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1883661372845187077⟩, ⟨false, 1883661372845187077⟩⟩ ⟨⟨false, 18345999785606472⟩, ⟨false, 18345999785606472⟩⟩ ⟨⟨false, 145435544748655945⟩, ⟨false, 145435544748655945⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6999379808230819⟩, ⟨false, 147259447956021705⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B4_low1 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B4.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1883661372845187077⟩, ⟨false, 1883661372845187077⟩⟩ ⟨⟨false, 18345999785606472⟩, ⟨false, 18345999785606472⟩⟩ ⟨⟨false, 145435544748655945⟩, ⟨false, 145435544748655945⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G1B4.lowPanels =
      [some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 21986356368762581⟩, ⟨false, 45236822269319481⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B4_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B4.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1883661372845187077⟩, ⟨false, 1883661372845187077⟩⟩ ⟨⟨false, 18345999785606472⟩, ⟨false, 18345999785606472⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G1B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3807547029167182⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B4_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B4.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1883661372845187077⟩, ⟨false, 1883661372845187077⟩⟩ ⟨⟨false, 18345999785606472⟩, ⟨false, 18345999785606472⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G1B4.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨6595, 7168⟩, [⟨false, 21267726919223707⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B4_high2 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B4.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1883661372845187077⟩, ⟨false, 1883661372845187077⟩⟩ ⟨⟨false, 18345999785606472⟩, ⟨false, 18345999785606472⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S08G1B4.highPanels =
      [some ⟨⟨6595, 7168⟩, ⟨1023, 1024⟩, [⟨false, 3448177224565172⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6999379808230819⟩, ⟨false, 147259447956021705⟩)]⟩,
      some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 21986356368762581⟩, ⟨false, 45236822269319481⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3807547029167182⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨6595, 7168⟩, [⟨false, 21267726919223707⟩]⟩,
      some ⟨⟨6595, 7168⟩, ⟨1023, 1024⟩, [⟨false, 3448177224565172⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G1B4_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G1B4_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B4.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1883661372845187077⟩, ⟨false, 1883661372845187077⟩⟩ ⟨⟨false, 18345999785606472⟩, ⟨false, 18345999785606472⟩⟩ ⟨⟨false, 145435544748655945⟩, ⟨false, 145435544748655945⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S08G1B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B4.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1883661372845187077⟩, ⟨false, 1883661372845187077⟩⟩ ⟨⟨false, 18345999785606472⟩, ⟨false, 18345999785606472⟩⟩ ⟨⟨false, 145435544748655945⟩, ⟨false, 145435544748655945⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S08G1B4_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B4.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1883661372845187077⟩, ⟨false, 1883661372845187077⟩⟩ ⟨⟨false, 18345999785606472⟩, ⟨false, 18345999785606472⟩⟩ ⟨⟨false, 145435544748655945⟩, ⟨false, 145435544748655945⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G1B4.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B4.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1883661372845187077⟩, ⟨false, 1883661372845187077⟩⟩ ⟨⟨false, 18345999785606472⟩, ⟨false, 18345999785606472⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G1B4.highPanels)) (congrArg₂ List.append supCol3N5S08G1B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B4.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1883661372845187077⟩, ⟨false, 1883661372845187077⟩⟩ ⟨⟨false, 18345999785606472⟩, ⟨false, 18345999785606472⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G1B4.highPanels)) (congrArg₂ List.append supCol3N5S08G1B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B4.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1883661372845187077⟩, ⟨false, 1883661372845187077⟩⟩ ⟨⟨false, 18345999785606472⟩, ⟨false, 18345999785606472⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S08G1B4.highPanels)) (congrArg₂ List.append supCol3N5S08G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B4.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1883661372845187077⟩, ⟨false, 1883661372845187077⟩⟩ ⟨⟨false, 18345999785606472⟩, ⟨false, 18345999785606472⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S08G1B4.highPanels))) = []))))))))
    supCol3N5S08G1B4_fin

private theorem supCol3N5S08G1B5_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B5 =
      some (⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩, ⟨⟨false, 1863409174250574171⟩, ⟨false, 1863409174250574171⟩⟩, ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩, ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B5_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B5.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1863409174250574171⟩, ⟨false, 1863409174250574171⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G1B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4603402499716754⟩, ⟨false, 132165816667896046⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B5_low1 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B5.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1863409174250574171⟩, ⟨false, 1863409174250574171⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G1B5.lowPanels =
      [some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 19789983472502609⟩, ⟨false, 56325042399357080⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B5_low2 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B5.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1863409174250574171⟩, ⟨false, 1863409174250574171⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S08G1B5.lowPanels =
      [some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 3939236759325096⟩, ⟨false, 3447852258154799⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B5_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B5.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1863409174250574171⟩, ⟨false, 1863409174250574171⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G1B5.highPanels =
      [some ⟨⟨7, 20⟩, ⟨787, 1400⟩, [⟨false, 4095263817967878⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B5_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B5.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1863409174250574171⟩, ⟨false, 1863409174250574171⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G1B5.highPanels =
      [some ⟨⟨787, 1400⟩, ⟨10643, 14336⟩, [⟨false, 5003630816908566⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B5_high2 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B5.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1863409174250574171⟩, ⟨false, 1863409174250574171⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S08G1B5.highPanels =
      [some ⟨⟨10643, 14336⟩, ⟨1023, 1024⟩, [⟨false, 19894559667049081⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G1B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4603402499716754⟩, ⟨false, 132165816667896046⟩)]⟩,
      some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 19789983472502609⟩, ⟨false, 56325042399357080⟩)]⟩,
      some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 3939236759325096⟩, ⟨false, 3447852258154799⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨787, 1400⟩, [⟨false, 4095263817967878⟩]⟩,
      some ⟨⟨787, 1400⟩, ⟨10643, 14336⟩, [⟨false, 5003630816908566⟩]⟩,
      some ⟨⟨10643, 14336⟩, ⟨1023, 1024⟩, [⟨false, 19894559667049081⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G1B5_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨182901, 200000⟩ ⟨748703, 800000⟩ supCol3N5S08G1B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G1B5_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1863409174250574171⟩, ⟨false, 1863409174250574171⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S08G1B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1863409174250574171⟩, ⟨false, 1863409174250574171⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S08G1B5_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1863409174250574171⟩, ⟨false, 1863409174250574171⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S08G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S08G1B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1863409174250574171⟩, ⟨false, 1863409174250574171⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S08G1B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1863409174250574171⟩, ⟨false, 1863409174250574171⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G1B5.highPanels)) (congrArg₂ List.append supCol3N5S08G1B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1863409174250574171⟩, ⟨false, 1863409174250574171⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G1B5.highPanels)) (congrArg₂ List.append supCol3N5S08G1B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1863409174250574171⟩, ⟨false, 1863409174250574171⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S08G1B5.highPanels)) (congrArg₂ List.append supCol3N5S08G1B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G1B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1863409174250574171⟩, ⟨false, 1863409174250574171⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S08G1B5.highPanels))) = []))))))))
    supCol3N5S08G1B5_fin

private theorem supCol3N5S08G1_ok :
    checkSupportHGroupSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ supCol3N5S08G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S08G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S08G1B0, supCol3N5S08G1B1, supCol3N5S08G1B2, supCol3N5S08G1B3, supCol3N5S08G1B4, supCol3N5S08G1B5] at hsc
  cases hsc with
  | head => exact supCol3N5S08G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S08G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S08G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S08G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S08G1B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S08G1B5_ok
            | tail _ hsc =>
              nomatch hsc

private theorem supCol3N5S08G2_head :
    checkSupportHGroupHeader ⟨193, 160⟩ supCol3N5S08G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G2B0_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B0 =
      some (⟨⟨false, 2461192293192963953⟩, ⟨false, 2461192293192963953⟩⟩, ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩, ⟨⟨false, 13784341954311990⟩, ⟨false, 13784341954311990⟩⟩, ⟨⟨false, 126064524216690974⟩, ⟨false, 126064524216690974⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B0.c
      ⟨⟨false, 2461192293192963953⟩, ⟨false, 2461192293192963953⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 13784341954311990⟩, ⟨false, 13784341954311990⟩⟩ ⟨⟨false, 126064524216690974⟩, ⟨false, 126064524216690974⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4169, 12800⟩, [(⟨false, 24026140641227141⟩, ⟨false, 190372818616892982⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B0_low1 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B0.c
      ⟨⟨false, 2461192293192963953⟩, ⟨false, 2461192293192963953⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 13784341954311990⟩, ⟨false, 13784341954311990⟩⟩ ⟨⟨false, 126064524216690974⟩, ⟨false, 126064524216690974⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B0.lowPanels =
      [some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 3812077714184170⟩, ⟨false, 2772318960186137⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B0.c
      ⟨⟨false, 2461192293192963953⟩, ⟨false, 2461192293192963953⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 13784341954311990⟩, ⟨false, 13784341954311990⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6029, 7168⟩, [⟨false, 18546798667901489⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B0.c
      ⟨⟨false, 2461192293192963953⟩, ⟨false, 2461192293192963953⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 13784341954311990⟩, ⟨false, 13784341954311990⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B0.highPanels =
      [some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11042038688879388⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4169, 12800⟩, [(⟨false, 24026140641227141⟩, ⟨false, 190372818616892982⟩)]⟩,
      some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 3812077714184170⟩, ⟨false, 2772318960186137⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6029, 7168⟩, [⟨false, 18546798667901489⟩]⟩,
      some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11042038688879388⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G2B0_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G2B0_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B0.c ⟨⟨false, 2461192293192963953⟩, ⟨false, 2461192293192963953⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 13784341954311990⟩, ⟨false, 13784341954311990⟩⟩ ⟨⟨false, 126064524216690974⟩, ⟨false, 126064524216690974⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B0.c ⟨⟨false, 2461192293192963953⟩, ⟨false, 2461192293192963953⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 13784341954311990⟩, ⟨false, 13784341954311990⟩⟩ ⟨⟨false, 126064524216690974⟩, ⟨false, 126064524216690974⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B0.c ⟨⟨false, 2461192293192963953⟩, ⟨false, 2461192293192963953⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 13784341954311990⟩, ⟨false, 13784341954311990⟩⟩ ⟨⟨false, 126064524216690974⟩, ⟨false, 126064524216690974⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B0.c ⟨⟨false, 2461192293192963953⟩, ⟨false, 2461192293192963953⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 13784341954311990⟩, ⟨false, 13784341954311990⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B0.highPanels)) (congrArg₂ List.append supCol3N5S08G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B0.c ⟨⟨false, 2461192293192963953⟩, ⟨false, 2461192293192963953⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 13784341954311990⟩, ⟨false, 13784341954311990⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B0.highPanels)) (congrArg₂ List.append supCol3N5S08G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B0.c ⟨⟨false, 2461192293192963953⟩, ⟨false, 2461192293192963953⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 13784341954311990⟩, ⟨false, 13784341954311990⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G2B0.highPanels))) = []))))))
    supCol3N5S08G2B0_fin

private theorem supCol3N5S08G2B1_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B1 =
      some (⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩, ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩, ⟨⟨false, 16359182130301869⟩, ⟨false, 16359182130301869⟩⟩, ⟨⟨false, 137334820332663905⟩, ⟨false, 137334820332663905⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B1_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B1.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 16359182130301869⟩, ⟨false, 16359182130301869⟩⟩ ⟨⟨false, 137334820332663905⟩, ⟨false, 137334820332663905⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16841078283218868⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B1_low1 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B1.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 16359182130301869⟩, ⟨false, 16359182130301869⟩⟩ ⟨⟨false, 137334820332663905⟩, ⟨false, 137334820332663905⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B1.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11530623032411372⟩, ⟨false, 13209909593652260⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B1_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B1.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 16359182130301869⟩, ⟨false, 16359182130301869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 7876311404470191⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B1_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B1.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 16359182130301869⟩, ⟨false, 16359182130301869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B1.highPanels =
      [some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 21143254801259338⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16841078283218868⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11530623032411372⟩, ⟨false, 13209909593652260⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 7876311404470191⟩]⟩,
      some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 21143254801259338⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G2B1_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G2B1_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B1.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 16359182130301869⟩, ⟨false, 16359182130301869⟩⟩ ⟨⟨false, 137334820332663905⟩, ⟨false, 137334820332663905⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B1.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B1.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 16359182130301869⟩, ⟨false, 16359182130301869⟩⟩ ⟨⟨false, 137334820332663905⟩, ⟨false, 137334820332663905⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B1.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B1.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 16359182130301869⟩, ⟨false, 16359182130301869⟩⟩ ⟨⟨false, 137334820332663905⟩, ⟨false, 137334820332663905⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G2B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B1.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 16359182130301869⟩, ⟨false, 16359182130301869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B1.highPanels)) (congrArg₂ List.append supCol3N5S08G2B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B1.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 16359182130301869⟩, ⟨false, 16359182130301869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B1.highPanels)) (congrArg₂ List.append supCol3N5S08G2B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B1.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 16359182130301869⟩, ⟨false, 16359182130301869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G2B1.highPanels))) = []))))))
    supCol3N5S08G2B1_fin

private theorem supCol3N5S08G2B2_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B2 =
      some (⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩, ⟨⟨false, 2086142221792192862⟩, ⟨false, 2086142221792192862⟩⟩, ⟨⟨false, 17976420328026000⟩, ⟨false, 17976420328026000⟩⟩, ⟨⟨false, 143963195199442714⟩, ⟨false, 143963195199442714⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B2_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B2.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2086142221792192862⟩, ⟨false, 2086142221792192862⟩⟩ ⟨⟨false, 17976420328026000⟩, ⟨false, 17976420328026000⟩⟩ ⟨⟨false, 143963195199442714⟩, ⟨false, 143963195199442714⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11966554257001974⟩, ⟨false, 166667324362224020⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B2_low1 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B2.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2086142221792192862⟩, ⟨false, 2086142221792192862⟩⟩ ⟨⟨false, 17976420328026000⟩, ⟨false, 17976420328026000⟩⟩ ⟨⟨false, 143963195199442714⟩, ⟨false, 143963195199442714⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B2.lowPanels =
      [some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 16934428529300920⟩, ⟨false, 25845572257478986⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B2_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B2.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2086142221792192862⟩, ⟨false, 2086142221792192862⟩⟩ ⟨⟨false, 17976420328026000⟩, ⟨false, 17976420328026000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4050265849222608⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B2_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B2.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2086142221792192862⟩, ⟨false, 2086142221792192862⟩⟩ ⟨⟨false, 17976420328026000⟩, ⟨false, 17976420328026000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B2.highPanels =
      [some ⟨⟨171, 280⟩, ⟨1023, 1024⟩, [⟨false, 24529772256457605⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11966554257001974⟩, ⟨false, 166667324362224020⟩)]⟩,
      some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 16934428529300920⟩, ⟨false, 25845572257478986⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4050265849222608⟩]⟩,
      some ⟨⟨171, 280⟩, ⟨1023, 1024⟩, [⟨false, 24529772256457605⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G2B2_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G2B2_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B2.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2086142221792192862⟩, ⟨false, 2086142221792192862⟩⟩ ⟨⟨false, 17976420328026000⟩, ⟨false, 17976420328026000⟩⟩ ⟨⟨false, 143963195199442714⟩, ⟨false, 143963195199442714⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B2.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B2.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2086142221792192862⟩, ⟨false, 2086142221792192862⟩⟩ ⟨⟨false, 17976420328026000⟩, ⟨false, 17976420328026000⟩⟩ ⟨⟨false, 143963195199442714⟩, ⟨false, 143963195199442714⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B2.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B2.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2086142221792192862⟩, ⟨false, 2086142221792192862⟩⟩ ⟨⟨false, 17976420328026000⟩, ⟨false, 17976420328026000⟩⟩ ⟨⟨false, 143963195199442714⟩, ⟨false, 143963195199442714⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G2B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B2.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2086142221792192862⟩, ⟨false, 2086142221792192862⟩⟩ ⟨⟨false, 17976420328026000⟩, ⟨false, 17976420328026000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B2.highPanels)) (congrArg₂ List.append supCol3N5S08G2B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B2.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2086142221792192862⟩, ⟨false, 2086142221792192862⟩⟩ ⟨⟨false, 17976420328026000⟩, ⟨false, 17976420328026000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B2.highPanels)) (congrArg₂ List.append supCol3N5S08G2B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B2.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2086142221792192862⟩, ⟨false, 2086142221792192862⟩⟩ ⟨⟨false, 17976420328026000⟩, ⟨false, 17976420328026000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G2B2.highPanels))) = []))))))
    supCol3N5S08G2B2_fin

private theorem supCol3N5S08G2B3_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B3 =
      some (⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩, ⟨⟨false, 2005455242716810255⟩, ⟨false, 2005455242716810255⟩⟩, ⟨⟨false, 18411847549921177⟩, ⟨false, 18411847549921177⟩⟩, ⟨⟨false, 145696310796969093⟩, ⟨false, 145696310796969093⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B3_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B3.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2005455242716810255⟩, ⟨false, 2005455242716810255⟩⟩ ⟨⟨false, 18411847549921177⟩, ⟨false, 18411847549921177⟩⟩ ⟨⟨false, 145696310796969093⟩, ⟨false, 145696310796969093⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4903382438979285⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B3_low1 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B3.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2005455242716810255⟩, ⟨false, 2005455242716810255⟩⟩ ⟨⟨false, 18411847549921177⟩, ⟨false, 18411847549921177⟩⟩ ⟨⟨false, 145696310796969093⟩, ⟨false, 145696310796969093⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B3.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨1733, 5120⟩, [(⟨false, 22346571973893317⟩, ⟨false, 56613958545491224⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B3_low2 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B3.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2005455242716810255⟩, ⟨false, 2005455242716810255⟩⟩ ⟨⟨false, 18411847549921177⟩, ⟨false, 18411847549921177⟩⟩ ⟨⟨false, 145696310796969093⟩, ⟨false, 145696310796969093⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S08G2B3.lowPanels =
      [some ⟨⟨1733, 5120⟩, ⟨9, 25⟩, [(⟨false, 1748444165179387⟩, ⟨false, 1285437653913719⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B3_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B3.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2005455242716810255⟩, ⟨false, 2005455242716810255⟩⟩ ⟨⟨false, 18411847549921177⟩, ⟨false, 18411847549921177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3954873465414041⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B3_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B3.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2005455242716810255⟩, ⟨false, 2005455242716810255⟩⟩ ⟨⟨false, 18411847549921177⟩, ⟨false, 18411847549921177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B3.highPanels =
      [some ⟨⟨421, 700⟩, ⟨12907, 14336⟩, [⟨false, 19427173677800213⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B3_high2 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B3.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2005455242716810255⟩, ⟨false, 2005455242716810255⟩⟩ ⟨⟨false, 18411847549921177⟩, ⟨false, 18411847549921177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S08G2B3.highPanels =
      [some ⟨⟨12907, 14336⟩, ⟨1023, 1024⟩, [⟨false, 5150020644925564⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4903382438979285⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨1733, 5120⟩, [(⟨false, 22346571973893317⟩, ⟨false, 56613958545491224⟩)]⟩,
      some ⟨⟨1733, 5120⟩, ⟨9, 25⟩, [(⟨false, 1748444165179387⟩, ⟨false, 1285437653913719⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3954873465414041⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨12907, 14336⟩, [⟨false, 19427173677800213⟩]⟩,
      some ⟨⟨12907, 14336⟩, ⟨1023, 1024⟩, [⟨false, 5150020644925564⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G2B3_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G2B3_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B3.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2005455242716810255⟩, ⟨false, 2005455242716810255⟩⟩ ⟨⟨false, 18411847549921177⟩, ⟨false, 18411847549921177⟩⟩ ⟨⟨false, 145696310796969093⟩, ⟨false, 145696310796969093⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B3.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2005455242716810255⟩, ⟨false, 2005455242716810255⟩⟩ ⟨⟨false, 18411847549921177⟩, ⟨false, 18411847549921177⟩⟩ ⟨⟨false, 145696310796969093⟩, ⟨false, 145696310796969093⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B3_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B3.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2005455242716810255⟩, ⟨false, 2005455242716810255⟩⟩ ⟨⟨false, 18411847549921177⟩, ⟨false, 18411847549921177⟩⟩ ⟨⟨false, 145696310796969093⟩, ⟨false, 145696310796969093⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S08G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B3_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B3.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2005455242716810255⟩, ⟨false, 2005455242716810255⟩⟩ ⟨⟨false, 18411847549921177⟩, ⟨false, 18411847549921177⟩⟩ ⟨⟨false, 145696310796969093⟩, ⟨false, 145696310796969093⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S08G2B3.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B3.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2005455242716810255⟩, ⟨false, 2005455242716810255⟩⟩ ⟨⟨false, 18411847549921177⟩, ⟨false, 18411847549921177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B3.highPanels)) (congrArg₂ List.append supCol3N5S08G2B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B3.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2005455242716810255⟩, ⟨false, 2005455242716810255⟩⟩ ⟨⟨false, 18411847549921177⟩, ⟨false, 18411847549921177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B3.highPanels)) (congrArg₂ List.append supCol3N5S08G2B3_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B3.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2005455242716810255⟩, ⟨false, 2005455242716810255⟩⟩ ⟨⟨false, 18411847549921177⟩, ⟨false, 18411847549921177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S08G2B3.highPanels)) (congrArg₂ List.append supCol3N5S08G2B3_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B3.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2005455242716810255⟩, ⟨false, 2005455242716810255⟩⟩ ⟨⟨false, 18411847549921177⟩, ⟨false, 18411847549921177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S08G2B3.highPanels))) = []))))))))
    supCol3N5S08G2B3_fin

private theorem supCol3N5S08G2B4_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B4 =
      some (⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩, ⟨⟨false, 1983957202799195614⟩, ⟨false, 1983957202799195614⟩⟩, ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩, ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B4_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B4.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1983957202799195614⟩, ⟨false, 1983957202799195614⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4921053978480130⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B4_low1 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B4.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1983957202799195614⟩, ⟨false, 1983957202799195614⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B4.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20336753671331990⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B4_low2 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B4.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1983957202799195614⟩, ⟨false, 1983957202799195614⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S08G2B4.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3802770837365185⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B4_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B4.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1983957202799195614⟩, ⟨false, 1983957202799195614⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3967392245047782⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B4_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B4.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1983957202799195614⟩, ⟨false, 1983957202799195614⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B4.highPanels =
      [some ⟨⟨421, 700⟩, ⟨11775, 14336⟩, [⟨false, 11337026818744375⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B4_high2 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B4.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1983957202799195614⟩, ⟨false, 1983957202799195614⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S08G2B4.highPanels =
      [some ⟨⟨11775, 14336⟩, ⟨1023, 1024⟩, [⟨false, 13158242531122663⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4921053978480130⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20336753671331990⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3802770837365185⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3967392245047782⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨11775, 14336⟩, [⟨false, 11337026818744375⟩]⟩,
      some ⟨⟨11775, 14336⟩, ⟨1023, 1024⟩, [⟨false, 13158242531122663⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G2B4_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G2B4_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B4.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1983957202799195614⟩, ⟨false, 1983957202799195614⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B4.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1983957202799195614⟩, ⟨false, 1983957202799195614⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B4.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1983957202799195614⟩, ⟨false, 1983957202799195614⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S08G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B4.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1983957202799195614⟩, ⟨false, 1983957202799195614⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S08G2B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B4.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1983957202799195614⟩, ⟨false, 1983957202799195614⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B4.highPanels)) (congrArg₂ List.append supCol3N5S08G2B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B4.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1983957202799195614⟩, ⟨false, 1983957202799195614⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B4.highPanels)) (congrArg₂ List.append supCol3N5S08G2B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B4.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1983957202799195614⟩, ⟨false, 1983957202799195614⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S08G2B4.highPanels)) (congrArg₂ List.append supCol3N5S08G2B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B4.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1983957202799195614⟩, ⟨false, 1983957202799195614⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S08G2B4.highPanels))) = []))))))))
    supCol3N5S08G2B4_fin

private theorem supCol3N5S08G2B5_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B5 =
      some (⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩, ⟨⟨false, 1975988239704058686⟩, ⟨false, 1975988239704058686⟩⟩, ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩, ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B5_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B5.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1975988239704058686⟩, ⟨false, 1975988239704058686⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4921053977412739⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B5_low1 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B5.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1975988239704058686⟩, ⟨false, 1975988239704058686⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B5.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20336753671331990⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B5_low2 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B5.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1975988239704058686⟩, ⟨false, 1975988239704058686⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S08G2B5.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3801480024124455⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B5_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B5.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1975988239704058686⟩, ⟨false, 1975988239704058686⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B5.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3967392245047782⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B5_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B5.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1975988239704058686⟩, ⟨false, 1975988239704058686⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B5.highPanels =
      [some ⟨⟨421, 700⟩, ⟨6029, 7168⟩, [⟨false, 13383226001730221⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B5_high2 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B5.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1975988239704058686⟩, ⟨false, 1975988239704058686⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S08G2B5.highPanels =
      [some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11127130522894019⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4921053977412739⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20336753671331990⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3801480024124455⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3967392245047782⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨6029, 7168⟩, [⟨false, 13383226001730221⟩]⟩,
      some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11127130522894019⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G2B5_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G2B5_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1975988239704058686⟩, ⟨false, 1975988239704058686⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B5.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1975988239704058686⟩, ⟨false, 1975988239704058686⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B5.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B5_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1975988239704058686⟩, ⟨false, 1975988239704058686⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S08G2B5.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1975988239704058686⟩, ⟨false, 1975988239704058686⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S08G2B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1975988239704058686⟩, ⟨false, 1975988239704058686⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B5.highPanels)) (congrArg₂ List.append supCol3N5S08G2B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1975988239704058686⟩, ⟨false, 1975988239704058686⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B5.highPanels)) (congrArg₂ List.append supCol3N5S08G2B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1975988239704058686⟩, ⟨false, 1975988239704058686⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S08G2B5.highPanels)) (congrArg₂ List.append supCol3N5S08G2B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B5.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1975988239704058686⟩, ⟨false, 1975988239704058686⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S08G2B5.highPanels))) = []))))))))
    supCol3N5S08G2B5_fin

private theorem supCol3N5S08G2B6_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B6 =
      some (⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩, ⟨⟨false, 1974505833623860233⟩, ⟨false, 1974505833623860233⟩⟩, ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩, ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B6_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B6.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1974505833623860233⟩, ⟨false, 1974505833623860233⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B6.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4921053977213519⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B6_low1 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B6.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1974505833623860233⟩, ⟨false, 1974505833623860233⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B6.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20336753671331990⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B6_low2 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B6.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1974505833623860233⟩, ⟨false, 1974505833623860233⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S08G2B6.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3801241536647067⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B6_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B6.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1974505833623860233⟩, ⟨false, 1974505833623860233⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B6.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3967392245047782⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B6_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B6.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1974505833623860233⟩, ⟨false, 1974505833623860233⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B6.highPanels =
      [some ⟨⟨421, 700⟩, ⟨6029, 7168⟩, [⟨false, 13383226001730221⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B6_high2 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B6.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1974505833623860233⟩, ⟨false, 1974505833623860233⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S08G2B6.highPanels =
      [some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11127130522894019⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B6_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B6 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4921053977213519⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20336753671331990⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3801241536647067⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3967392245047782⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨6029, 7168⟩, [⟨false, 13383226001730221⟩]⟩,
      some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11127130522894019⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G2B6_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B6 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G2B6_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B6.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1974505833623860233⟩, ⟨false, 1974505833623860233⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B6.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B6_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B6.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1974505833623860233⟩, ⟨false, 1974505833623860233⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B6.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B6_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B6.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1974505833623860233⟩, ⟨false, 1974505833623860233⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S08G2B6.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B6_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B6.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1974505833623860233⟩, ⟨false, 1974505833623860233⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S08G2B6.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B6.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1974505833623860233⟩, ⟨false, 1974505833623860233⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B6.highPanels)) (congrArg₂ List.append supCol3N5S08G2B6_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B6.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1974505833623860233⟩, ⟨false, 1974505833623860233⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B6.highPanels)) (congrArg₂ List.append supCol3N5S08G2B6_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B6.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1974505833623860233⟩, ⟨false, 1974505833623860233⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S08G2B6.highPanels)) (congrArg₂ List.append supCol3N5S08G2B6_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B6.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1974505833623860233⟩, ⟨false, 1974505833623860233⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S08G2B6.highPanels))) = []))))))))
    supCol3N5S08G2B6_fin

private theorem supCol3N5S08G2B7_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B7 =
      some (⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩, ⟨⟨false, 1957222613035687877⟩, ⟨false, 1957222613035687877⟩⟩, ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩, ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B7_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B7.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1957222613035687877⟩, ⟨false, 1957222613035687877⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B7.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4921053974875582⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B7_low1 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B7.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1957222613035687877⟩, ⟨false, 1957222613035687877⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B7.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20336753671331990⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B7_low2 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B7.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1957222613035687877⟩, ⟨false, 1957222613035687877⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S08G2B7.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3798498639164698⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B7_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B7.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1957222613035687877⟩, ⟨false, 1957222613035687877⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G2B7.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3967392245047782⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B7_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B7.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1957222613035687877⟩, ⟨false, 1957222613035687877⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G2B7.highPanels =
      [some ⟨⟨421, 700⟩, ⟨6029, 7168⟩, [⟨false, 13383226001730221⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B7_high2 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B7.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1957222613035687877⟩, ⟨false, 1957222613035687877⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S08G2B7.highPanels =
      [some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11127130522894019⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G2B7_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B7 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4921053974875582⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20336753671331990⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3798498639164698⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3967392245047782⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨6029, 7168⟩, [⟨false, 13383226001730221⟩]⟩,
      some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11127130522894019⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G2B7_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨748703, 800000⟩ ⟨382901, 400000⟩ supCol3N5S08G2B7 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G2B7_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B7.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1957222613035687877⟩, ⟨false, 1957222613035687877⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B7.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B7_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B7.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1957222613035687877⟩, ⟨false, 1957222613035687877⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B7.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B7_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B7.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1957222613035687877⟩, ⟨false, 1957222613035687877⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S08G2B7.lowPanels)) (congrArg₂ List.append supCol3N5S08G2B7_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B7.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1957222613035687877⟩, ⟨false, 1957222613035687877⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 146235067164443144⟩, ⟨false, 146235067164443144⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S08G2B7.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B7.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1957222613035687877⟩, ⟨false, 1957222613035687877⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G2B7.highPanels)) (congrArg₂ List.append supCol3N5S08G2B7_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B7.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1957222613035687877⟩, ⟨false, 1957222613035687877⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G2B7.highPanels)) (congrArg₂ List.append supCol3N5S08G2B7_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B7.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1957222613035687877⟩, ⟨false, 1957222613035687877⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S08G2B7.highPanels)) (congrArg₂ List.append supCol3N5S08G2B7_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G2B7.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 1957222613035687877⟩, ⟨false, 1957222613035687877⟩⟩ ⟨⟨false, 18548266107571221⟩, ⟨false, 18548266107571221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S08G2B7.highPanels))) = []))))))))
    supCol3N5S08G2B7_fin

private theorem supCol3N5S08G2_ok :
    checkSupportHGroupSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ supCol3N5S08G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S08G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S08G2B0, supCol3N5S08G2B1, supCol3N5S08G2B2, supCol3N5S08G2B3, supCol3N5S08G2B4, supCol3N5S08G2B5, supCol3N5S08G2B6, supCol3N5S08G2B7] at hsc
  cases hsc with
  | head => exact supCol3N5S08G2B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S08G2B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S08G2B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S08G2B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S08G2B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S08G2B5_ok
            | tail _ hsc =>
              cases hsc with
              | head => exact supCol3N5S08G2B6_ok
              | tail _ hsc =>
                cases hsc with
                | head => exact supCol3N5S08G2B7_ok
                | tail _ hsc =>
                  nomatch hsc

private theorem supCol3N5S08G3_head :
    checkSupportHGroupHeader ⟨193, 160⟩ supCol3N5S08G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G3B0_bds :
    computeSubcellBounds ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨382901, 400000⟩ ⟨1, 1⟩ supCol3N5S08G3B0 =
      some (⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩, ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩, ⟨⟨false, 17252404304201508⟩, ⟨false, 17252404304201508⟩⟩, ⟨⟨false, 141034279267437835⟩, ⟨false, 141034279267437835⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G3B0_low0 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G3B0.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 17252404304201508⟩, ⟨false, 17252404304201508⟩⟩ ⟨⟨false, 141034279267437835⟩, ⟨false, 141034279267437835⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17262771080115074⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G3B0_low1 :
    evalSupportLowChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G3B0.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 17252404304201508⟩, ⟨false, 17252404304201508⟩⟩ ⟨⟨false, 141034279267437835⟩, ⟨false, 141034279267437835⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G3B0.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11309665528636443⟩, ⟨false, 13179610427941208⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G3B0_high0 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G3B0.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 17252404304201508⟩, ⟨false, 17252404304201508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S08G3B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7665035404450444⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G3B0_high1 :
    evalSupportHighChunk16 [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G3B0.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 17252404304201508⟩, ⟨false, 17252404304201508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S08G3B0.highPanels =
      [some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21248037099793787⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S08G3B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨382901, 400000⟩ ⟨1, 1⟩ supCol3N5S08G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17262771080115074⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11309665528636443⟩, ⟨false, 13179610427941208⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7665035404450444⟩]⟩,
      some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21248037099793787⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S08G3B0_ok :
    checkSupportSubcellSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨382901, 400000⟩ ⟨1, 1⟩ supCol3N5S08G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S08G3B0_bds supCol3N5Sl08_a0_eq supCol3N5Sl08_endN_eq supCol3N5Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G3B0.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 17252404304201508⟩, ⟨false, 17252404304201508⟩⟩ ⟨⟨false, 141034279267437835⟩, ⟨false, 141034279267437835⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S08G3B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G3B0.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 17252404304201508⟩, ⟨false, 17252404304201508⟩⟩ ⟨⟨false, 141034279267437835⟩, ⟨false, 141034279267437835⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S08G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G3B0.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 17252404304201508⟩, ⟨false, 17252404304201508⟩⟩ ⟨⟨false, 141034279267437835⟩, ⟨false, 141034279267437835⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G3B0.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 17252404304201508⟩, ⟨false, 17252404304201508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S08G3B0.highPanels)) (congrArg₂ List.append supCol3N5S08G3B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G3B0.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 17252404304201508⟩, ⟨false, 17252404304201508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S08G3B0.highPanels)) (congrArg₂ List.append supCol3N5S08G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ supCol3N5S08G3B0.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2147037369708170194⟩, ⟨false, 2147037369708170194⟩⟩ ⟨⟨false, 17252404304201508⟩, ⟨false, 17252404304201508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S08G3B0.highPanels))) = []))))))
    supCol3N5S08G3B0_fin

private theorem supCol3N5S08G3_ok :
    checkSupportHGroupSpec [5] ⟨771, 640⟩ ⟨193, 160⟩ ⟨13, 5⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ supCol3N5S08G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S08G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S08G3B0] at hsc
  cases hsc with
  | head => exact supCol3N5S08G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip08_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip08 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip08_head supCol3N5Strip08_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S08G0, supCol3N5S08G1, supCol3N5S08G2, supCol3N5S08G3] at hgrp
  cases hgrp with
  | head => exact supCol3N5S08G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S08G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S08G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N5S08G3_ok
        | tail _ hgrp =>
          nomatch hgrp

end BerryEsseen
