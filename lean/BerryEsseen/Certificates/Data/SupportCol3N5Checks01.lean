module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 01)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl01_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl01_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl01_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip01_dbase :
    computeStripDBaseHi supCol3N5Strip01.rhoLo supCol3N5Strip01.rhoHi supCol3N5Strip01.R
      supCol3N5Strip01.bRhoHiHi supCol3N5Strip01.bRhoLoHi supCol3N5Strip01.sRhoLo = some ⟨false, 2463530829657796388⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip01_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip01 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G0_head :
    checkSupportHGroupHeader ⟨1537, 1280⟩ supCol3N5S01G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G0B0_bds :
    computeSubcellBounds ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩ ⟨false, 2463530829657796388⟩
      ⟨83279, 100000⟩ ⟨183279, 200000⟩ supCol3N5S01G0B0 =
      some (⟨⟨false, 2440938027667882006⟩, ⟨false, 2440938027667882006⟩⟩, ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩, ⟨⟨false, 15313764901245891⟩, ⟨false, 15313764901245891⟩⟩, ⟨⟨false, 132874259625933330⟩, ⟨false, 132874259625933330⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G0B0.c
      ⟨⟨false, 2440938027667882006⟩, ⟨false, 2440938027667882006⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 15313764901245891⟩, ⟨false, 15313764901245891⟩⟩ ⟨⟨false, 132874259625933330⟩, ⟨false, 132874259625933330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29221239477188392⟩, ⟨false, 191455487039586964⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G0B0.c
      ⟨⟨false, 2440938027667882006⟩, ⟨false, 2440938027667882006⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 15313764901245891⟩, ⟨false, 15313764901245891⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨183, 256⟩, [⟨false, 7371859445600460⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G0B0.c
      ⟨⟨false, 2440938027667882006⟩, ⟨false, 2440938027667882006⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 15313764901245891⟩, ⟨false, 15313764901245891⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G0B0.highPanels =
      [some ⟨⟨183, 256⟩, ⟨1023, 1024⟩, [⟨false, 20853057962443950⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨83279, 100000⟩ ⟨183279, 200000⟩ supCol3N5S01G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29221239477188392⟩, ⟨false, 191455487039586964⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨183, 256⟩, [⟨false, 7371859445600460⟩]⟩,
      some ⟨⟨183, 256⟩, ⟨1023, 1024⟩, [⟨false, 20853057962443950⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G0B0_ok :
    checkSupportSubcellSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ ⟨83279, 100000⟩ ⟨183279, 200000⟩ supCol3N5S01G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S01G0B0_bds supCol3N5Sl01_a0_eq supCol3N5Sl01_endN_eq supCol3N5Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G0B0.c ⟨⟨false, 2440938027667882006⟩, ⟨false, 2440938027667882006⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 15313764901245891⟩, ⟨false, 15313764901245891⟩⟩ ⟨⟨false, 132874259625933330⟩, ⟨false, 132874259625933330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S01G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G0B0.c ⟨⟨false, 2440938027667882006⟩, ⟨false, 2440938027667882006⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 15313764901245891⟩, ⟨false, 15313764901245891⟩⟩ ⟨⟨false, 132874259625933330⟩, ⟨false, 132874259625933330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S01G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G0B0.c ⟨⟨false, 2440938027667882006⟩, ⟨false, 2440938027667882006⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 15313764901245891⟩, ⟨false, 15313764901245891⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G0B0.highPanels)) (congrArg₂ List.append supCol3N5S01G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G0B0.c ⟨⟨false, 2440938027667882006⟩, ⟨false, 2440938027667882006⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 15313764901245891⟩, ⟨false, 15313764901245891⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G0B0.highPanels)) (congrArg₂ List.append supCol3N5S01G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G0B0.c ⟨⟨false, 2440938027667882006⟩, ⟨false, 2440938027667882006⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 15313764901245891⟩, ⟨false, 15313764901245891⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G0B0.highPanels))) = []))))))
    supCol3N5S01G0B0_fin

private theorem supCol3N5S01G0_ok :
    checkSupportHGroupSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ supCol3N5S01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S01G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S01G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S01G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S01G1_head :
    checkSupportHGroupHeader ⟨1537, 1280⟩ supCol3N5S01G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G1B0_bds :
    computeSubcellBounds ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩ ⟨false, 2463530829657796388⟩
      ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B0 =
      some (⟨⟨false, 2444168182646723798⟩, ⟨false, 2444168182646723798⟩⟩, ⟨⟨false, 2119839542741442246⟩, ⟨false, 2119839542741442246⟩⟩, ⟨⟨false, 11974543367775294⟩, ⟨false, 11974543367775294⟩⟩, ⟨⟨false, 117497695962752532⟩, ⟨false, 117497695962752532⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B0.c
      ⟨⟨false, 2444168182646723798⟩, ⟨false, 2444168182646723798⟩⟩ ⟨⟨false, 2119839542741442246⟩, ⟨false, 2119839542741442246⟩⟩ ⟨⟨false, 11974543367775294⟩, ⟨false, 11974543367775294⟩⟩ ⟨⟨false, 117497695962752532⟩, ⟨false, 117497695962752532⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28137342628976941⟩, ⟨false, 192020466466163018⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B0.c
      ⟨⟨false, 2444168182646723798⟩, ⟨false, 2444168182646723798⟩⟩ ⟨⟨false, 2119839542741442246⟩, ⟨false, 2119839542741442246⟩⟩ ⟨⟨false, 11974543367775294⟩, ⟨false, 11974543367775294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17157955990262447⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B0.c
      ⟨⟨false, 2444168182646723798⟩, ⟨false, 2444168182646723798⟩⟩ ⟨⟨false, 2119839542741442246⟩, ⟨false, 2119839542741442246⟩⟩ ⟨⟨false, 11974543367775294⟩, ⟨false, 11974543367775294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G1B0.highPanels =
      [some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11415619541922030⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28137342628976941⟩, ⟨false, 192020466466163018⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17157955990262447⟩]⟩,
      some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11415619541922030⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G1B0_ok :
    checkSupportSubcellSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S01G1B0_bds supCol3N5Sl01_a0_eq supCol3N5Sl01_endN_eq supCol3N5Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B0.c ⟨⟨false, 2444168182646723798⟩, ⟨false, 2444168182646723798⟩⟩ ⟨⟨false, 2119839542741442246⟩, ⟨false, 2119839542741442246⟩⟩ ⟨⟨false, 11974543367775294⟩, ⟨false, 11974543367775294⟩⟩ ⟨⟨false, 117497695962752532⟩, ⟨false, 117497695962752532⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S01G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B0.c ⟨⟨false, 2444168182646723798⟩, ⟨false, 2444168182646723798⟩⟩ ⟨⟨false, 2119839542741442246⟩, ⟨false, 2119839542741442246⟩⟩ ⟨⟨false, 11974543367775294⟩, ⟨false, 11974543367775294⟩⟩ ⟨⟨false, 117497695962752532⟩, ⟨false, 117497695962752532⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S01G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B0.c ⟨⟨false, 2444168182646723798⟩, ⟨false, 2444168182646723798⟩⟩ ⟨⟨false, 2119839542741442246⟩, ⟨false, 2119839542741442246⟩⟩ ⟨⟨false, 11974543367775294⟩, ⟨false, 11974543367775294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G1B0.highPanels)) (congrArg₂ List.append supCol3N5S01G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B0.c ⟨⟨false, 2444168182646723798⟩, ⟨false, 2444168182646723798⟩⟩ ⟨⟨false, 2119839542741442246⟩, ⟨false, 2119839542741442246⟩⟩ ⟨⟨false, 11974543367775294⟩, ⟨false, 11974543367775294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G1B0.highPanels)) (congrArg₂ List.append supCol3N5S01G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B0.c ⟨⟨false, 2444168182646723798⟩, ⟨false, 2444168182646723798⟩⟩ ⟨⟨false, 2119839542741442246⟩, ⟨false, 2119839542741442246⟩⟩ ⟨⟨false, 11974543367775294⟩, ⟨false, 11974543367775294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G1B0.highPanels))) = []))))))
    supCol3N5S01G1B0_fin

private theorem supCol3N5S01G1B1_bds :
    computeSubcellBounds ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩ ⟨false, 2463530829657796388⟩
      ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B1 =
      some (⟨⟨false, 2461170259026270341⟩, ⟨false, 2461170259026270341⟩⟩, ⟨⟨false, 2074053487770552573⟩, ⟨false, 2074053487770552573⟩⟩, ⟨⟨false, 14687968654701805⟩, ⟨false, 14687968654701805⟩⟩, ⟨⟨false, 130130991393276533⟩, ⟨false, 130130991393276533⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B1.c
      ⟨⟨false, 2461170259026270341⟩, ⟨false, 2461170259026270341⟩⟩ ⟨⟨false, 2074053487770552573⟩, ⟨false, 2074053487770552573⟩⟩ ⟨⟨false, 14687968654701805⟩, ⟨false, 14687968654701805⟩⟩ ⟨⟨false, 130130991393276533⟩, ⟨false, 130130991393276533⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 23771993297034160⟩, ⟨false, 189555593680121501⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B1_low1 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B1.c
      ⟨⟨false, 2461170259026270341⟩, ⟨false, 2461170259026270341⟩⟩ ⟨⟨false, 2074053487770552573⟩, ⟨false, 2074053487770552573⟩⟩ ⟨⟨false, 14687968654701805⟩, ⟨false, 14687968654701805⟩⟩ ⟨⟨false, 130130991393276533⟩, ⟨false, 130130991393276533⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G1B1.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4004795575641376⟩, ⟨false, 3111053952669726⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B1.c
      ⟨⟨false, 2461170259026270341⟩, ⟨false, 2461170259026270341⟩⟩ ⟨⟨false, 2074053487770552573⟩, ⟨false, 2074053487770552573⟩⟩ ⟨⟨false, 14687968654701805⟩, ⟨false, 14687968654701805⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G1B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10372172450342504⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B1.c
      ⟨⟨false, 2461170259026270341⟩, ⟨false, 2461170259026270341⟩⟩ ⟨⟨false, 2074053487770552573⟩, ⟨false, 2074053487770552573⟩⟩ ⟨⟨false, 14687968654701805⟩, ⟨false, 14687968654701805⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G1B1.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18225758522899584⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 23771993297034160⟩, ⟨false, 189555593680121501⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4004795575641376⟩, ⟨false, 3111053952669726⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10372172450342504⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18225758522899584⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G1B1_ok :
    checkSupportSubcellSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S01G1B1_bds supCol3N5Sl01_a0_eq supCol3N5Sl01_endN_eq supCol3N5Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B1.c ⟨⟨false, 2461170259026270341⟩, ⟨false, 2461170259026270341⟩⟩ ⟨⟨false, 2074053487770552573⟩, ⟨false, 2074053487770552573⟩⟩ ⟨⟨false, 14687968654701805⟩, ⟨false, 14687968654701805⟩⟩ ⟨⟨false, 130130991393276533⟩, ⟨false, 130130991393276533⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S01G1B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B1.c ⟨⟨false, 2461170259026270341⟩, ⟨false, 2461170259026270341⟩⟩ ⟨⟨false, 2074053487770552573⟩, ⟨false, 2074053487770552573⟩⟩ ⟨⟨false, 14687968654701805⟩, ⟨false, 14687968654701805⟩⟩ ⟨⟨false, 130130991393276533⟩, ⟨false, 130130991393276533⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S01G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B1.c ⟨⟨false, 2461170259026270341⟩, ⟨false, 2461170259026270341⟩⟩ ⟨⟨false, 2074053487770552573⟩, ⟨false, 2074053487770552573⟩⟩ ⟨⟨false, 14687968654701805⟩, ⟨false, 14687968654701805⟩⟩ ⟨⟨false, 130130991393276533⟩, ⟨false, 130130991393276533⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B1.c ⟨⟨false, 2461170259026270341⟩, ⟨false, 2461170259026270341⟩⟩ ⟨⟨false, 2074053487770552573⟩, ⟨false, 2074053487770552573⟩⟩ ⟨⟨false, 14687968654701805⟩, ⟨false, 14687968654701805⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G1B1.highPanels)) (congrArg₂ List.append supCol3N5S01G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B1.c ⟨⟨false, 2461170259026270341⟩, ⟨false, 2461170259026270341⟩⟩ ⟨⟨false, 2074053487770552573⟩, ⟨false, 2074053487770552573⟩⟩ ⟨⟨false, 14687968654701805⟩, ⟨false, 14687968654701805⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G1B1.highPanels)) (congrArg₂ List.append supCol3N5S01G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B1.c ⟨⟨false, 2461170259026270341⟩, ⟨false, 2461170259026270341⟩⟩ ⟨⟨false, 2074053487770552573⟩, ⟨false, 2074053487770552573⟩⟩ ⟨⟨false, 14687968654701805⟩, ⟨false, 14687968654701805⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G1B1.highPanels))) = []))))))
    supCol3N5S01G1B1_fin

private theorem supCol3N5S01G1B2_bds :
    computeSubcellBounds ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩ ⟨false, 2463530829657796388⟩
      ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B2 =
      some (⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩, ⟨⟨false, 1990753445754637684⟩, ⟨false, 1990753445754637684⟩⟩, ⟨⟨false, 16391566606406450⟩, ⟨false, 16391566606406450⟩⟩, ⟨⟨false, 137470686456136798⟩, ⟨false, 137470686456136798⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B2.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1990753445754637684⟩, ⟨false, 1990753445754637684⟩⟩ ⟨⟨false, 16391566606406450⟩, ⟨false, 16391566606406450⟩⟩ ⟨⟨false, 137470686456136798⟩, ⟨false, 137470686456136798⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16862538258247520⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B2.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1990753445754637684⟩, ⟨false, 1990753445754637684⟩⟩ ⟨⟨false, 16391566606406450⟩, ⟨false, 16391566606406450⟩⟩ ⟨⟨false, 137470686456136798⟩, ⟨false, 137470686456136798⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G1B2.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 10935698174831760⟩, ⟨false, 13179532345762739⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B2.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1990753445754637684⟩, ⟨false, 1990753445754637684⟩⟩ ⟨⟨false, 16391566606406450⟩, ⟨false, 16391566606406450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G1B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5793513196882745⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B2.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1990753445754637684⟩, ⟨false, 1990753445754637684⟩⟩ ⟨⟨false, 16391566606406450⟩, ⟨false, 16391566606406450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G1B2.highPanels =
      [some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22655089252555596⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16862538258247520⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 10935698174831760⟩, ⟨false, 13179532345762739⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5793513196882745⟩]⟩,
      some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22655089252555596⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G1B2_ok :
    checkSupportSubcellSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S01G1B2_bds supCol3N5Sl01_a0_eq supCol3N5Sl01_endN_eq supCol3N5Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B2.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1990753445754637684⟩, ⟨false, 1990753445754637684⟩⟩ ⟨⟨false, 16391566606406450⟩, ⟨false, 16391566606406450⟩⟩ ⟨⟨false, 137470686456136798⟩, ⟨false, 137470686456136798⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S01G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B2.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1990753445754637684⟩, ⟨false, 1990753445754637684⟩⟩ ⟨⟨false, 16391566606406450⟩, ⟨false, 16391566606406450⟩⟩ ⟨⟨false, 137470686456136798⟩, ⟨false, 137470686456136798⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S01G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B2.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1990753445754637684⟩, ⟨false, 1990753445754637684⟩⟩ ⟨⟨false, 16391566606406450⟩, ⟨false, 16391566606406450⟩⟩ ⟨⟨false, 137470686456136798⟩, ⟨false, 137470686456136798⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B2.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1990753445754637684⟩, ⟨false, 1990753445754637684⟩⟩ ⟨⟨false, 16391566606406450⟩, ⟨false, 16391566606406450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G1B2.highPanels)) (congrArg₂ List.append supCol3N5S01G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B2.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1990753445754637684⟩, ⟨false, 1990753445754637684⟩⟩ ⟨⟨false, 16391566606406450⟩, ⟨false, 16391566606406450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G1B2.highPanels)) (congrArg₂ List.append supCol3N5S01G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B2.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1990753445754637684⟩, ⟨false, 1990753445754637684⟩⟩ ⟨⟨false, 16391566606406450⟩, ⟨false, 16391566606406450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G1B2.highPanels))) = []))))))
    supCol3N5S01G1B2_fin

private theorem supCol3N5S01G1B3_bds :
    computeSubcellBounds ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩ ⟨false, 2463530829657796388⟩
      ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B3 =
      some (⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩, ⟨⟨false, 1912463761859862805⟩, ⟨false, 1912463761859862805⟩⟩, ⟨⟨false, 17321072892585915⟩, ⟨false, 17321072892585915⟩⟩, ⟨⟨false, 141314675178217158⟩, ⟨false, 141314675178217158⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B3_low0 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B3.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912463761859862805⟩, ⟨false, 1912463761859862805⟩⟩ ⟨⟨false, 17321072892585915⟩, ⟨false, 17321072892585915⟩⟩ ⟨⟨false, 141314675178217158⟩, ⟨false, 141314675178217158⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14500664259745146⟩, ⟨false, 173746568465170902⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B3_low1 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B3.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912463761859862805⟩, ⟨false, 1912463761859862805⟩⟩ ⟨⟨false, 17321072892585915⟩, ⟨false, 17321072892585915⟩⟩ ⟨⟨false, 141314675178217158⟩, ⟨false, 141314675178217158⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G1B3.lowPanels =
      [some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 13935465785202590⟩, ⟨false, 18774509989465148⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B3_high0 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B3.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912463761859862805⟩, ⟨false, 1912463761859862805⟩⟩ ⟨⟨false, 17321072892585915⟩, ⟨false, 17321072892585915⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G1B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨327, 512⟩, [⟨false, 4429721170798015⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B3_high1 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B3.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912463761859862805⟩, ⟨false, 1912463761859862805⟩⟩ ⟨⟨false, 17321072892585915⟩, ⟨false, 17321072892585915⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G1B3.highPanels =
      [some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 23708698699859328⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14500664259745146⟩, ⟨false, 173746568465170902⟩)]⟩,
      some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 13935465785202590⟩, ⟨false, 18774509989465148⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨327, 512⟩, [⟨false, 4429721170798015⟩]⟩,
      some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 23708698699859328⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G1B3_ok :
    checkSupportSubcellSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S01G1B3_bds supCol3N5Sl01_a0_eq supCol3N5Sl01_endN_eq supCol3N5Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B3.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912463761859862805⟩, ⟨false, 1912463761859862805⟩⟩ ⟨⟨false, 17321072892585915⟩, ⟨false, 17321072892585915⟩⟩ ⟨⟨false, 141314675178217158⟩, ⟨false, 141314675178217158⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S01G1B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B3.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912463761859862805⟩, ⟨false, 1912463761859862805⟩⟩ ⟨⟨false, 17321072892585915⟩, ⟨false, 17321072892585915⟩⟩ ⟨⟨false, 141314675178217158⟩, ⟨false, 141314675178217158⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S01G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B3.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912463761859862805⟩, ⟨false, 1912463761859862805⟩⟩ ⟨⟨false, 17321072892585915⟩, ⟨false, 17321072892585915⟩⟩ ⟨⟨false, 141314675178217158⟩, ⟨false, 141314675178217158⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B3.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912463761859862805⟩, ⟨false, 1912463761859862805⟩⟩ ⟨⟨false, 17321072892585915⟩, ⟨false, 17321072892585915⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G1B3.highPanels)) (congrArg₂ List.append supCol3N5S01G1B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B3.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912463761859862805⟩, ⟨false, 1912463761859862805⟩⟩ ⟨⟨false, 17321072892585915⟩, ⟨false, 17321072892585915⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G1B3.highPanels)) (congrArg₂ List.append supCol3N5S01G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B3.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912463761859862805⟩, ⟨false, 1912463761859862805⟩⟩ ⟨⟨false, 17321072892585915⟩, ⟨false, 17321072892585915⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G1B3.highPanels))) = []))))))
    supCol3N5S01G1B3_fin

private theorem supCol3N5S01G1B4_bds :
    computeSubcellBounds ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩ ⟨false, 2463530829657796388⟩
      ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B4 =
      some (⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩, ⟨⟨false, 1863074152212225962⟩, ⟨false, 1863074152212225962⟩⟩, ⟨⟨false, 17803953649110939⟩, ⟨false, 17803953649110939⟩⟩, ⟨⟨false, 143270935744426363⟩, ⟨false, 143270935744426363⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B4_low0 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B4.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1863074152212225962⟩, ⟨false, 1863074152212225962⟩⟩ ⟨⟨false, 17803953649110939⟩, ⟨false, 17803953649110939⟩⟩ ⟨⟨false, 143270935744426363⟩, ⟨false, 143270935744426363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6900051254885637⟩, ⟨false, 147259447956021705⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B4_low1 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B4.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1863074152212225962⟩, ⟨false, 1863074152212225962⟩⟩ ⟨⟨false, 17803953649110939⟩, ⟨false, 17803953649110939⟩⟩ ⟨⟨false, 143270935744426363⟩, ⟨false, 143270935744426363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G1B4.lowPanels =
      [some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 21698357551594335⟩, ⟨false, 45236822269319481⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B4_high0 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B4.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1863074152212225962⟩, ⟨false, 1863074152212225962⟩⟩ ⟨⟨false, 17803953649110939⟩, ⟨false, 17803953649110939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G1B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3690948044080893⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B4_high1 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B4.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1863074152212225962⟩, ⟨false, 1863074152212225962⟩⟩ ⟨⟨false, 17803953649110939⟩, ⟨false, 17803953649110939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G1B4.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨6595, 7168⟩, [⟨false, 20882558997049165⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B4_high2 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B4.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1863074152212225962⟩, ⟨false, 1863074152212225962⟩⟩ ⟨⟨false, 17803953649110939⟩, ⟨false, 17803953649110939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S01G1B4.highPanels =
      [some ⟨⟨6595, 7168⟩, ⟨1023, 1024⟩, [⟨false, 3433894478897529⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6900051254885637⟩, ⟨false, 147259447956021705⟩)]⟩,
      some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 21698357551594335⟩, ⟨false, 45236822269319481⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3690948044080893⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨6595, 7168⟩, [⟨false, 20882558997049165⟩]⟩,
      some ⟨⟨6595, 7168⟩, ⟨1023, 1024⟩, [⟨false, 3433894478897529⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G1B4_ok :
    checkSupportSubcellSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S01G1B4_bds supCol3N5Sl01_a0_eq supCol3N5Sl01_endN_eq supCol3N5Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B4.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1863074152212225962⟩, ⟨false, 1863074152212225962⟩⟩ ⟨⟨false, 17803953649110939⟩, ⟨false, 17803953649110939⟩⟩ ⟨⟨false, 143270935744426363⟩, ⟨false, 143270935744426363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S01G1B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B4.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1863074152212225962⟩, ⟨false, 1863074152212225962⟩⟩ ⟨⟨false, 17803953649110939⟩, ⟨false, 17803953649110939⟩⟩ ⟨⟨false, 143270935744426363⟩, ⟨false, 143270935744426363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S01G1B4_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B4.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1863074152212225962⟩, ⟨false, 1863074152212225962⟩⟩ ⟨⟨false, 17803953649110939⟩, ⟨false, 17803953649110939⟩⟩ ⟨⟨false, 143270935744426363⟩, ⟨false, 143270935744426363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G1B4.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B4.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1863074152212225962⟩, ⟨false, 1863074152212225962⟩⟩ ⟨⟨false, 17803953649110939⟩, ⟨false, 17803953649110939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G1B4.highPanels)) (congrArg₂ List.append supCol3N5S01G1B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B4.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1863074152212225962⟩, ⟨false, 1863074152212225962⟩⟩ ⟨⟨false, 17803953649110939⟩, ⟨false, 17803953649110939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G1B4.highPanels)) (congrArg₂ List.append supCol3N5S01G1B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B4.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1863074152212225962⟩, ⟨false, 1863074152212225962⟩⟩ ⟨⟨false, 17803953649110939⟩, ⟨false, 17803953649110939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S01G1B4.highPanels)) (congrArg₂ List.append supCol3N5S01G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B4.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1863074152212225962⟩, ⟨false, 1863074152212225962⟩⟩ ⟨⟨false, 17803953649110939⟩, ⟨false, 17803953649110939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S01G1B4.highPanels))) = []))))))))
    supCol3N5S01G1B4_fin

private theorem supCol3N5S01G1B5_bds :
    computeSubcellBounds ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩ ⟨false, 2463530829657796388⟩
      ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B5 =
      some (⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩, ⟨⟨false, 1843454582420015064⟩, ⟨false, 1843454582420015064⟩⟩, ⟨⟨false, 18119961701110401⟩, ⟨false, 18119961701110401⟩⟩, ⟨⟨false, 144536824054849933⟩, ⟨false, 144536824054849933⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B5_low0 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B5.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1843454582420015064⟩, ⟨false, 1843454582420015064⟩⟩ ⟨⟨false, 18119961701110401⟩, ⟨false, 18119961701110401⟩⟩ ⟨⟨false, 144536824054849933⟩, ⟨false, 144536824054849933⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G1B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4540840716204293⟩, ⟨false, 132165816667896046⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B5_low1 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B5.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1843454582420015064⟩, ⟨false, 1843454582420015064⟩⟩ ⟨⟨false, 18119961701110401⟩, ⟨false, 18119961701110401⟩⟩ ⟨⟨false, 144536824054849933⟩, ⟨false, 144536824054849933⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G1B5.lowPanels =
      [some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 19545469032296712⟩, ⟨false, 56325042399357080⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B5_low2 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B5.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1843454582420015064⟩, ⟨false, 1843454582420015064⟩⟩ ⟨⟨false, 18119961701110401⟩, ⟨false, 18119961701110401⟩⟩ ⟨⟨false, 144536824054849933⟩, ⟨false, 144536824054849933⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S01G1B5.lowPanels =
      [some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 3888855839509275⟩, ⟨false, 3447852258154799⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B5_high0 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B5.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1843454582420015064⟩, ⟨false, 1843454582420015064⟩⟩ ⟨⟨false, 18119961701110401⟩, ⟨false, 18119961701110401⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G1B5.highPanels =
      [some ⟨⟨7, 20⟩, ⟨221, 400⟩, [⟨false, 3888363263384114⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B5_high1 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B5.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1843454582420015064⟩, ⟨false, 1843454582420015064⟩⟩ ⟨⟨false, 18119961701110401⟩, ⟨false, 18119961701110401⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G1B5.highPanels =
      [some ⟨⟨221, 400⟩, ⟨369, 512⟩, [⟨false, 3648422956411616⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B5_high2 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B5.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1843454582420015064⟩, ⟨false, 1843454582420015064⟩⟩ ⟨⟨false, 18119961701110401⟩, ⟨false, 18119961701110401⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S01G1B5.highPanels =
      [some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 20910880966201063⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G1B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4540840716204293⟩, ⟨false, 132165816667896046⟩)]⟩,
      some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 19545469032296712⟩, ⟨false, 56325042399357080⟩)]⟩,
      some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 3888855839509275⟩, ⟨false, 3447852258154799⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨221, 400⟩, [⟨false, 3888363263384114⟩]⟩,
      some ⟨⟨221, 400⟩, ⟨369, 512⟩, [⟨false, 3648422956411616⟩]⟩,
      some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 20910880966201063⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G1B5_ok :
    checkSupportSubcellSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ ⟨183279, 200000⟩ ⟨749837, 800000⟩ supCol3N5S01G1B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S01G1B5_bds supCol3N5Sl01_a0_eq supCol3N5Sl01_endN_eq supCol3N5Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1843454582420015064⟩, ⟨false, 1843454582420015064⟩⟩ ⟨⟨false, 18119961701110401⟩, ⟨false, 18119961701110401⟩⟩ ⟨⟨false, 144536824054849933⟩, ⟨false, 144536824054849933⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S01G1B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1843454582420015064⟩, ⟨false, 1843454582420015064⟩⟩ ⟨⟨false, 18119961701110401⟩, ⟨false, 18119961701110401⟩⟩ ⟨⟨false, 144536824054849933⟩, ⟨false, 144536824054849933⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S01G1B5_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1843454582420015064⟩, ⟨false, 1843454582420015064⟩⟩ ⟨⟨false, 18119961701110401⟩, ⟨false, 18119961701110401⟩⟩ ⟨⟨false, 144536824054849933⟩, ⟨false, 144536824054849933⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S01G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S01G1B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1843454582420015064⟩, ⟨false, 1843454582420015064⟩⟩ ⟨⟨false, 18119961701110401⟩, ⟨false, 18119961701110401⟩⟩ ⟨⟨false, 144536824054849933⟩, ⟨false, 144536824054849933⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S01G1B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1843454582420015064⟩, ⟨false, 1843454582420015064⟩⟩ ⟨⟨false, 18119961701110401⟩, ⟨false, 18119961701110401⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G1B5.highPanels)) (congrArg₂ List.append supCol3N5S01G1B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1843454582420015064⟩, ⟨false, 1843454582420015064⟩⟩ ⟨⟨false, 18119961701110401⟩, ⟨false, 18119961701110401⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G1B5.highPanels)) (congrArg₂ List.append supCol3N5S01G1B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1843454582420015064⟩, ⟨false, 1843454582420015064⟩⟩ ⟨⟨false, 18119961701110401⟩, ⟨false, 18119961701110401⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S01G1B5.highPanels)) (congrArg₂ List.append supCol3N5S01G1B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G1B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1843454582420015064⟩, ⟨false, 1843454582420015064⟩⟩ ⟨⟨false, 18119961701110401⟩, ⟨false, 18119961701110401⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S01G1B5.highPanels))) = []))))))))
    supCol3N5S01G1B5_fin

private theorem supCol3N5S01G1_ok :
    checkSupportHGroupSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ supCol3N5S01G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S01G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S01G1B0, supCol3N5S01G1B1, supCol3N5S01G1B2, supCol3N5S01G1B3, supCol3N5S01G1B4, supCol3N5S01G1B5] at hsc
  cases hsc with
  | head => exact supCol3N5S01G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S01G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S01G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S01G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S01G1B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S01G1B5_ok
            | tail _ hsc =>
              nomatch hsc

private theorem supCol3N5S01G2_head :
    checkSupportHGroupHeader ⟨1537, 1280⟩ supCol3N5S01G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G2B0_bds :
    computeSubcellBounds ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩ ⟨false, 2463530829657796388⟩
      ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B0 =
      some (⟨⟨false, 2439809584574787955⟩, ⟨false, 2439809584574787955⟩⟩, ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩, ⟨⟨false, 12655340402625812⟩, ⟨false, 12655340402625812⟩⟩, ⟨⟨false, 120791614354255453⟩, ⟨false, 120791614354255453⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B0.c
      ⟨⟨false, 2439809584574787955⟩, ⟨false, 2439809584574787955⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 12655340402625812⟩, ⟨false, 12655340402625812⟩⟩ ⟨⟨false, 120791614354255453⟩, ⟨false, 120791614354255453⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 27856798655351956⟩, ⟨false, 191545897813061917⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B0.c
      ⟨⟨false, 2439809584574787955⟩, ⟨false, 2439809584574787955⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 12655340402625812⟩, ⟨false, 12655340402625812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G2B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨1429, 1792⟩, [⟨false, 13686025407934888⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B0.c
      ⟨⟨false, 2439809584574787955⟩, ⟨false, 2439809584574787955⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 12655340402625812⟩, ⟨false, 12655340402625812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G2B0.highPanels =
      [some ⟨⟨1429, 1792⟩, ⟨1023, 1024⟩, [⟨false, 15177683405339489⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 27856798655351956⟩, ⟨false, 191545897813061917⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨1429, 1792⟩, [⟨false, 13686025407934888⟩]⟩,
      some ⟨⟨1429, 1792⟩, ⟨1023, 1024⟩, [⟨false, 15177683405339489⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G2B0_ok :
    checkSupportSubcellSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S01G2B0_bds supCol3N5Sl01_a0_eq supCol3N5Sl01_endN_eq supCol3N5Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B0.c ⟨⟨false, 2439809584574787955⟩, ⟨false, 2439809584574787955⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 12655340402625812⟩, ⟨false, 12655340402625812⟩⟩ ⟨⟨false, 120791614354255453⟩, ⟨false, 120791614354255453⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S01G2B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B0.c ⟨⟨false, 2439809584574787955⟩, ⟨false, 2439809584574787955⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 12655340402625812⟩, ⟨false, 12655340402625812⟩⟩ ⟨⟨false, 120791614354255453⟩, ⟨false, 120791614354255453⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S01G2B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B0.c ⟨⟨false, 2439809584574787955⟩, ⟨false, 2439809584574787955⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 12655340402625812⟩, ⟨false, 12655340402625812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G2B0.highPanels)) (congrArg₂ List.append supCol3N5S01G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B0.c ⟨⟨false, 2439809584574787955⟩, ⟨false, 2439809584574787955⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 12655340402625812⟩, ⟨false, 12655340402625812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G2B0.highPanels)) (congrArg₂ List.append supCol3N5S01G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B0.c ⟨⟨false, 2439809584574787955⟩, ⟨false, 2439809584574787955⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 12655340402625812⟩, ⟨false, 12655340402625812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G2B0.highPanels))) = []))))))
    supCol3N5S01G2B0_fin

private theorem supCol3N5S01G2B1_bds :
    computeSubcellBounds ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩ ⟨false, 2463530829657796388⟩
      ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B1 =
      some (⟨⟨false, 2456457742449273888⟩, ⟨false, 2456457742449273888⟩⟩, ⟨⟨false, 2101641487982033918⟩, ⟨false, 2101641487982033918⟩⟩, ⟨⟨false, 15228802907434863⟩, ⟨false, 15228802907434863⟩⟩, ⟨⟨false, 132505148433564377⟩, ⟨false, 132505148433564377⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B1_low0 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B1.c
      ⟨⟨false, 2456457742449273888⟩, ⟨false, 2456457742449273888⟩⟩ ⟨⟨false, 2101641487982033918⟩, ⟨false, 2101641487982033918⟩⟩ ⟨⟨false, 15228802907434863⟩, ⟨false, 15228802907434863⟩⟩ ⟨⟨false, 132505148433564377⟩, ⟨false, 132505148433564377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G2B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7563, 25600⟩, [(⟨false, 21711926845454786⟩, ⟨false, 187052602981203707⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B1_low1 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B1.c
      ⟨⟨false, 2456457742449273888⟩, ⟨false, 2456457742449273888⟩⟩ ⟨⟨false, 2101641487982033918⟩, ⟨false, 2101641487982033918⟩⟩ ⟨⟨false, 15228802907434863⟩, ⟨false, 15228802907434863⟩⟩ ⟨⟨false, 132505148433564377⟩, ⟨false, 132505148433564377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G2B1.lowPanels =
      [some ⟨⟨7563, 25600⟩, ⟨9, 25⟩, [(⟨false, 6248866763448696⟩, ⟨false, 5570453144115602⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B1_high0 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B1.c
      ⟨⟨false, 2456457742449273888⟩, ⟨false, 2456457742449273888⟩⟩ ⟨⟨false, 2101641487982033918⟩, ⟨false, 2101641487982033918⟩⟩ ⟨⟨false, 15228802907434863⟩, ⟨false, 15228802907434863⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G2B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 7968031242686555⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B1_high1 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B1.c
      ⟨⟨false, 2456457742449273888⟩, ⟨false, 2456457742449273888⟩⟩ ⟨⟨false, 2101641487982033918⟩, ⟨false, 2101641487982033918⟩⟩ ⟨⟨false, 15228802907434863⟩, ⟨false, 15228802907434863⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G2B1.highPanels =
      [some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 20414880339388854⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7563, 25600⟩, [(⟨false, 21711926845454786⟩, ⟨false, 187052602981203707⟩)]⟩,
      some ⟨⟨7563, 25600⟩, ⟨9, 25⟩, [(⟨false, 6248866763448696⟩, ⟨false, 5570453144115602⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 7968031242686555⟩]⟩,
      some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 20414880339388854⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G2B1_ok :
    checkSupportSubcellSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S01G2B1_bds supCol3N5Sl01_a0_eq supCol3N5Sl01_endN_eq supCol3N5Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B1.c ⟨⟨false, 2456457742449273888⟩, ⟨false, 2456457742449273888⟩⟩ ⟨⟨false, 2101641487982033918⟩, ⟨false, 2101641487982033918⟩⟩ ⟨⟨false, 15228802907434863⟩, ⟨false, 15228802907434863⟩⟩ ⟨⟨false, 132505148433564377⟩, ⟨false, 132505148433564377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G2B1.lowPanels)) (congrArg₂ List.append supCol3N5S01G2B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B1.c ⟨⟨false, 2456457742449273888⟩, ⟨false, 2456457742449273888⟩⟩ ⟨⟨false, 2101641487982033918⟩, ⟨false, 2101641487982033918⟩⟩ ⟨⟨false, 15228802907434863⟩, ⟨false, 15228802907434863⟩⟩ ⟨⟨false, 132505148433564377⟩, ⟨false, 132505148433564377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G2B1.lowPanels)) (congrArg₂ List.append supCol3N5S01G2B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B1.c ⟨⟨false, 2456457742449273888⟩, ⟨false, 2456457742449273888⟩⟩ ⟨⟨false, 2101641487982033918⟩, ⟨false, 2101641487982033918⟩⟩ ⟨⟨false, 15228802907434863⟩, ⟨false, 15228802907434863⟩⟩ ⟨⟨false, 132505148433564377⟩, ⟨false, 132505148433564377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G2B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B1.c ⟨⟨false, 2456457742449273888⟩, ⟨false, 2456457742449273888⟩⟩ ⟨⟨false, 2101641487982033918⟩, ⟨false, 2101641487982033918⟩⟩ ⟨⟨false, 15228802907434863⟩, ⟨false, 15228802907434863⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G2B1.highPanels)) (congrArg₂ List.append supCol3N5S01G2B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B1.c ⟨⟨false, 2456457742449273888⟩, ⟨false, 2456457742449273888⟩⟩ ⟨⟨false, 2101641487982033918⟩, ⟨false, 2101641487982033918⟩⟩ ⟨⟨false, 15228802907434863⟩, ⟨false, 15228802907434863⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G2B1.highPanels)) (congrArg₂ List.append supCol3N5S01G2B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B1.c ⟨⟨false, 2456457742449273888⟩, ⟨false, 2456457742449273888⟩⟩ ⟨⟨false, 2101641487982033918⟩, ⟨false, 2101641487982033918⟩⟩ ⟨⟨false, 15228802907434863⟩, ⟨false, 15228802907434863⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G2B1.highPanels))) = []))))))
    supCol3N5S01G2B1_fin

private theorem supCol3N5S01G2B2_bds :
    computeSubcellBounds ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩ ⟨false, 2463530829657796388⟩
      ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B2 =
      some (⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩, ⟨⟨false, 2027951040205478805⟩, ⟨false, 2027951040205478805⟩⟩, ⟨⟨false, 16846444809894477⟩, ⟨false, 16846444809894477⟩⟩, ⟨⟨false, 139365090670152218⟩, ⟨false, 139365090670152218⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B2_low0 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B2.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2027951040205478805⟩, ⟨false, 2027951040205478805⟩⟩ ⟨⟨false, 16846444809894477⟩, ⟨false, 16846444809894477⟩⟩ ⟨⟨false, 139365090670152218⟩, ⟨false, 139365090670152218⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G2B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17078281268456761⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B2_low1 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B2.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2027951040205478805⟩, ⟨false, 2027951040205478805⟩⟩ ⟨⟨false, 16846444809894477⟩, ⟨false, 16846444809894477⟩⟩ ⟨⟨false, 139365090670152218⟩, ⟨false, 139365090670152218⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G2B2.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11069870003168463⟩, ⟨false, 13179532345762739⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B2_high0 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B2.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2027951040205478805⟩, ⟨false, 2027951040205478805⟩⟩ ⟨⟨false, 16846444809894477⟩, ⟨false, 16846444809894477⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G2B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨329, 512⟩, [⟨false, 4569321163156094⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B2_high1 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B2.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2027951040205478805⟩, ⟨false, 2027951040205478805⟩⟩ ⟨⟨false, 16846444809894477⟩, ⟨false, 16846444809894477⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G2B2.highPanels =
      [some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 23637329354378225⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17078281268456761⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11069870003168463⟩, ⟨false, 13179532345762739⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨329, 512⟩, [⟨false, 4569321163156094⟩]⟩,
      some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 23637329354378225⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G2B2_ok :
    checkSupportSubcellSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S01G2B2_bds supCol3N5Sl01_a0_eq supCol3N5Sl01_endN_eq supCol3N5Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B2.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2027951040205478805⟩, ⟨false, 2027951040205478805⟩⟩ ⟨⟨false, 16846444809894477⟩, ⟨false, 16846444809894477⟩⟩ ⟨⟨false, 139365090670152218⟩, ⟨false, 139365090670152218⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G2B2.lowPanels)) (congrArg₂ List.append supCol3N5S01G2B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B2.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2027951040205478805⟩, ⟨false, 2027951040205478805⟩⟩ ⟨⟨false, 16846444809894477⟩, ⟨false, 16846444809894477⟩⟩ ⟨⟨false, 139365090670152218⟩, ⟨false, 139365090670152218⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G2B2.lowPanels)) (congrArg₂ List.append supCol3N5S01G2B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B2.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2027951040205478805⟩, ⟨false, 2027951040205478805⟩⟩ ⟨⟨false, 16846444809894477⟩, ⟨false, 16846444809894477⟩⟩ ⟨⟨false, 139365090670152218⟩, ⟨false, 139365090670152218⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G2B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B2.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2027951040205478805⟩, ⟨false, 2027951040205478805⟩⟩ ⟨⟨false, 16846444809894477⟩, ⟨false, 16846444809894477⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G2B2.highPanels)) (congrArg₂ List.append supCol3N5S01G2B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B2.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2027951040205478805⟩, ⟨false, 2027951040205478805⟩⟩ ⟨⟨false, 16846444809894477⟩, ⟨false, 16846444809894477⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G2B2.highPanels)) (congrArg₂ List.append supCol3N5S01G2B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B2.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2027951040205478805⟩, ⟨false, 2027951040205478805⟩⟩ ⟨⟨false, 16846444809894477⟩, ⟨false, 16846444809894477⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G2B2.highPanels))) = []))))))
    supCol3N5S01G2B2_fin

private theorem supCol3N5S01G2B3_bds :
    computeSubcellBounds ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩ ⟨false, 2463530829657796388⟩
      ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B3 =
      some (⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩, ⟨⟨false, 1957022376188295857⟩, ⟨false, 1957022376188295857⟩⟩, ⟨⟨false, 17729731931984415⟩, ⟨false, 17729731931984415⟩⟩, ⟨⟨false, 142971987519582072⟩, ⟨false, 142971987519582072⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B3_low0 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B3.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1957022376188295857⟩, ⟨false, 1957022376188295857⟩⟩ ⟨⟨false, 17729731931984415⟩, ⟨false, 17729731931984415⟩⟩ ⟨⟨false, 142971987519582072⟩, ⟨false, 142971987519582072⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G2B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6886148774035980⟩, ⟨false, 147259447956021705⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B3_low1 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B3.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1957022376188295857⟩, ⟨false, 1957022376188295857⟩⟩ ⟨⟨false, 17729731931984415⟩, ⟨false, 17729731931984415⟩⟩ ⟨⟨false, 142971987519582072⟩, ⟨false, 142971987519582072⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G2B3.lowPanels =
      [some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 21670036036058393⟩, ⟨false, 45236822269319481⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B3_high0 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B3.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1957022376188295857⟩, ⟨false, 1957022376188295857⟩⟩ ⟨⟨false, 17729731931984415⟩, ⟨false, 17729731931984415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G2B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3819579949552152⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B3_high1 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B3.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1957022376188295857⟩, ⟨false, 1957022376188295857⟩⟩ ⟨⟨false, 17729731931984415⟩, ⟨false, 17729731931984415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G2B3.highPanels =
      [some ⟨⟨421, 700⟩, ⟨3439, 3584⟩, [⟨false, 23292133113225251⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B3_high2 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B3.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1957022376188295857⟩, ⟨false, 1957022376188295857⟩⟩ ⟨⟨false, 17729731931984415⟩, ⟨false, 17729731931984415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S01G2B3.highPanels =
      [some ⟨⟨3439, 3584⟩, ⟨1023, 1024⟩, [⟨false, 929685519342400⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6886148774035980⟩, ⟨false, 147259447956021705⟩)]⟩,
      some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 21670036036058393⟩, ⟨false, 45236822269319481⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3819579949552152⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨3439, 3584⟩, [⟨false, 23292133113225251⟩]⟩,
      some ⟨⟨3439, 3584⟩, ⟨1023, 1024⟩, [⟨false, 929685519342400⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G2B3_ok :
    checkSupportSubcellSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S01G2B3_bds supCol3N5Sl01_a0_eq supCol3N5Sl01_endN_eq supCol3N5Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B3.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1957022376188295857⟩, ⟨false, 1957022376188295857⟩⟩ ⟨⟨false, 17729731931984415⟩, ⟨false, 17729731931984415⟩⟩ ⟨⟨false, 142971987519582072⟩, ⟨false, 142971987519582072⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S01G2B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B3.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1957022376188295857⟩, ⟨false, 1957022376188295857⟩⟩ ⟨⟨false, 17729731931984415⟩, ⟨false, 17729731931984415⟩⟩ ⟨⟨false, 142971987519582072⟩, ⟨false, 142971987519582072⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S01G2B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B3.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1957022376188295857⟩, ⟨false, 1957022376188295857⟩⟩ ⟨⟨false, 17729731931984415⟩, ⟨false, 17729731931984415⟩⟩ ⟨⟨false, 142971987519582072⟩, ⟨false, 142971987519582072⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G2B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B3.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1957022376188295857⟩, ⟨false, 1957022376188295857⟩⟩ ⟨⟨false, 17729731931984415⟩, ⟨false, 17729731931984415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G2B3.highPanels)) (congrArg₂ List.append supCol3N5S01G2B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B3.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1957022376188295857⟩, ⟨false, 1957022376188295857⟩⟩ ⟨⟨false, 17729731931984415⟩, ⟨false, 17729731931984415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G2B3.highPanels)) (congrArg₂ List.append supCol3N5S01G2B3_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B3.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1957022376188295857⟩, ⟨false, 1957022376188295857⟩⟩ ⟨⟨false, 17729731931984415⟩, ⟨false, 17729731931984415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S01G2B3.highPanels)) (congrArg₂ List.append supCol3N5S01G2B3_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B3.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1957022376188295857⟩, ⟨false, 1957022376188295857⟩⟩ ⟨⟨false, 17729731931984415⟩, ⟨false, 17729731931984415⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S01G2B3.highPanels))) = []))))))))
    supCol3N5S01G2B3_fin

private theorem supCol3N5S01G2B4_bds :
    computeSubcellBounds ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩ ⟨false, 2463530829657796388⟩
      ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B4 =
      some (⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩, ⟨⟨false, 1912077765914285017⟩, ⟨false, 1912077765914285017⟩⟩, ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩, ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B4_low0 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B4.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912077765914285017⟩, ⟨false, 1912077765914285017⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G2B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4855877134652926⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B4_low1 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B4.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912077765914285017⟩, ⟨false, 1912077765914285017⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G2B4.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20092624493291429⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B4_low2 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B4.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912077765914285017⟩, ⟨false, 1912077765914285017⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S01G2B4.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3744250848277241⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B4_high0 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B4.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912077765914285017⟩, ⟨false, 1912077765914285017⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G2B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3733279699772039⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B4_high1 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B4.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912077765914285017⟩, ⟨false, 1912077765914285017⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G2B4.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨11209, 14336⟩, [⟨false, 7484395225550511⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B4_high2 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B4.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912077765914285017⟩, ⟨false, 1912077765914285017⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S01G2B4.highPanels =
      [some ⟨⟨11209, 14336⟩, ⟨1023, 1024⟩, [⟨false, 16706640957240861⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4855877134652926⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20092624493291429⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3744250848277241⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3733279699772039⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨11209, 14336⟩, [⟨false, 7484395225550511⟩]⟩,
      some ⟨⟨11209, 14336⟩, ⟨1023, 1024⟩, [⟨false, 16706640957240861⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G2B4_ok :
    checkSupportSubcellSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S01G2B4_bds supCol3N5Sl01_a0_eq supCol3N5Sl01_endN_eq supCol3N5Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B4.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912077765914285017⟩, ⟨false, 1912077765914285017⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S01G2B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B4.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912077765914285017⟩, ⟨false, 1912077765914285017⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S01G2B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B4.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912077765914285017⟩, ⟨false, 1912077765914285017⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S01G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S01G2B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B4.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912077765914285017⟩, ⟨false, 1912077765914285017⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S01G2B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B4.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912077765914285017⟩, ⟨false, 1912077765914285017⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G2B4.highPanels)) (congrArg₂ List.append supCol3N5S01G2B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B4.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912077765914285017⟩, ⟨false, 1912077765914285017⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G2B4.highPanels)) (congrArg₂ List.append supCol3N5S01G2B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B4.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912077765914285017⟩, ⟨false, 1912077765914285017⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S01G2B4.highPanels)) (congrArg₂ List.append supCol3N5S01G2B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B4.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1912077765914285017⟩, ⟨false, 1912077765914285017⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S01G2B4.highPanels))) = []))))))))
    supCol3N5S01G2B4_fin

private theorem supCol3N5S01G2B5_bds :
    computeSubcellBounds ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩ ⟨false, 2463530829657796388⟩
      ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B5 =
      some (⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩, ⟨⟨false, 1894316046658783384⟩, ⟨false, 1894316046658783384⟩⟩, ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩, ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B5_low0 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B5.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1894316046658783384⟩, ⟨false, 1894316046658783384⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G2B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4855877132108953⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B5_low1 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B5.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1894316046658783384⟩, ⟨false, 1894316046658783384⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G2B5.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20092624493291429⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B5_low2 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B5.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1894316046658783384⟩, ⟨false, 1894316046658783384⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S01G2B5.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3741844332961926⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B5_high0 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B5.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1894316046658783384⟩, ⟨false, 1894316046658783384⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G2B5.highPanels =
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3627499186684235⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B5_high1 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B5.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1894316046658783384⟩, ⟨false, 1894316046658783384⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G2B5.highPanels =
      [some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 6005664418022772⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B5_high2 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B5.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1894316046658783384⟩, ⟨false, 1894316046658783384⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S01G2B5.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18303241541132856⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G2B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4855877132108953⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20092624493291429⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3741844332961926⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3627499186684235⟩]⟩,
      some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 6005664418022772⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18303241541132856⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G2B5_ok :
    checkSupportSubcellSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ ⟨749837, 800000⟩ ⟨303279, 320000⟩ supCol3N5S01G2B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S01G2B5_bds supCol3N5Sl01_a0_eq supCol3N5Sl01_endN_eq supCol3N5Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1894316046658783384⟩, ⟨false, 1894316046658783384⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G2B5.lowPanels)) (congrArg₂ List.append supCol3N5S01G2B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1894316046658783384⟩, ⟨false, 1894316046658783384⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G2B5.lowPanels)) (congrArg₂ List.append supCol3N5S01G2B5_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1894316046658783384⟩, ⟨false, 1894316046658783384⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S01G2B5.lowPanels)) (congrArg₂ List.append supCol3N5S01G2B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1894316046658783384⟩, ⟨false, 1894316046658783384⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 144224206821602570⟩, ⟨false, 144224206821602570⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S01G2B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1894316046658783384⟩, ⟨false, 1894316046658783384⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G2B5.highPanels)) (congrArg₂ List.append supCol3N5S01G2B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1894316046658783384⟩, ⟨false, 1894316046658783384⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G2B5.highPanels)) (congrArg₂ List.append supCol3N5S01G2B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1894316046658783384⟩, ⟨false, 1894316046658783384⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S01G2B5.highPanels)) (congrArg₂ List.append supCol3N5S01G2B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G2B5.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 1894316046658783384⟩, ⟨false, 1894316046658783384⟩⟩ ⟨⟨false, 18041663504588309⟩, ⟨false, 18041663504588309⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S01G2B5.highPanels))) = []))))))))
    supCol3N5S01G2B5_fin

private theorem supCol3N5S01G2_ok :
    checkSupportHGroupSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ supCol3N5S01G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S01G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S01G2B0, supCol3N5S01G2B1, supCol3N5S01G2B2, supCol3N5S01G2B3, supCol3N5S01G2B4, supCol3N5S01G2B5] at hsc
  cases hsc with
  | head => exact supCol3N5S01G2B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S01G2B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S01G2B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S01G2B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S01G2B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S01G2B5_ok
            | tail _ hsc =>
              nomatch hsc

private theorem supCol3N5S01G3_head :
    checkSupportHGroupHeader ⟨1537, 1280⟩ supCol3N5S01G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G3B0_bds :
    computeSubcellBounds ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩ ⟨false, 2463530829657796388⟩
      ⟨303279, 320000⟩ ⟨383279, 400000⟩ supCol3N5S01G3B0 =
      some (⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩, ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩, ⟨⟨false, 17410763118029251⟩, ⟨false, 17410763118029251⟩⟩, ⟨⟨false, 141680073441510054⟩, ⟨false, 141680073441510054⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G3B0_low0 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G3B0.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 17410763118029251⟩, ⟨false, 17410763118029251⟩⟩ ⟨⟨false, 141680073441510054⟩, ⟨false, 141680073441510054⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11789527839723029⟩, ⟨false, 166667324362224020⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G3B0_low1 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G3B0.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 17410763118029251⟩, ⟨false, 17410763118029251⟩⟩ ⟨⟨false, 141680073441510054⟩, ⟨false, 141680073441510054⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G3B0.lowPanels =
      [some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 16697946667667403⟩, ⟨false, 25845572257478986⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G3B0_high0 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G3B0.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 17410763118029251⟩, ⟨false, 17410763118029251⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G3B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4065927486803843⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G3B0_high1 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G3B0.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 17410763118029251⟩, ⟨false, 17410763118029251⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G3B0.highPanels =
      [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 24035930881770037⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G3B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨303279, 320000⟩ ⟨383279, 400000⟩ supCol3N5S01G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11789527839723029⟩, ⟨false, 166667324362224020⟩)]⟩,
      some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 16697946667667403⟩, ⟨false, 25845572257478986⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4065927486803843⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 24035930881770037⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G3B0_ok :
    checkSupportSubcellSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ ⟨303279, 320000⟩ ⟨383279, 400000⟩ supCol3N5S01G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S01G3B0_bds supCol3N5Sl01_a0_eq supCol3N5Sl01_endN_eq supCol3N5Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G3B0.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 17410763118029251⟩, ⟨false, 17410763118029251⟩⟩ ⟨⟨false, 141680073441510054⟩, ⟨false, 141680073441510054⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S01G3B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G3B0.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 17410763118029251⟩, ⟨false, 17410763118029251⟩⟩ ⟨⟨false, 141680073441510054⟩, ⟨false, 141680073441510054⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S01G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G3B0.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 17410763118029251⟩, ⟨false, 17410763118029251⟩⟩ ⟨⟨false, 141680073441510054⟩, ⟨false, 141680073441510054⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G3B0.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 17410763118029251⟩, ⟨false, 17410763118029251⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G3B0.highPanels)) (congrArg₂ List.append supCol3N5S01G3B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G3B0.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 17410763118029251⟩, ⟨false, 17410763118029251⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G3B0.highPanels)) (congrArg₂ List.append supCol3N5S01G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G3B0.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 17410763118029251⟩, ⟨false, 17410763118029251⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G3B0.highPanels))) = []))))))
    supCol3N5S01G3B0_fin

private theorem supCol3N5S01G3_ok :
    checkSupportHGroupSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ supCol3N5S01G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S01G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S01G3B0] at hsc
  cases hsc with
  | head => exact supCol3N5S01G3B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S01G4_head :
    checkSupportHGroupHeader ⟨1537, 1280⟩ supCol3N5S01G4 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G4B0_bds :
    computeSubcellBounds ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩ ⟨false, 2463530829657796388⟩
      ⟨383279, 400000⟩ ⟨1, 1⟩ supCol3N5S01G4B0 =
      some (⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩, ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩, ⟨⟨false, 16772867344187174⟩, ⟨false, 16772867344187174⟩⟩, ⟨⟨false, 139060416564280888⟩, ⟨false, 139060416564280888⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G4B0_low0 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G4B0.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 16772867344187174⟩, ⟨false, 16772867344187174⟩⟩ ⟨⟨false, 139060416564280888⟩, ⟨false, 139060416564280888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G4B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17043569702521584⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G4B0_low1 :
    evalSupportLowChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G4B0.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 16772867344187174⟩, ⟨false, 16772867344187174⟩⟩ ⟨⟨false, 139060416564280888⟩, ⟨false, 139060416564280888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G4B0.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11050654111655269⟩, ⟨false, 13179532345762739⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G4B0_high0 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G4B0.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 16772867344187174⟩, ⟨false, 16772867344187174⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S01G4B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨329, 512⟩, [⟨false, 4561116634780510⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G4B0_high1 :
    evalSupportHighChunk16 [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G4B0.c
      ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 16772867344187174⟩, ⟨false, 16772867344187174⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S01G4B0.highPanels =
      [some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 23637329354378225⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S01G4B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨383279, 400000⟩ ⟨1, 1⟩ supCol3N5S01G4B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17043569702521584⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11050654111655269⟩, ⟨false, 13179532345762739⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨329, 512⟩, [⟨false, 4561116634780510⟩]⟩,
      some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 23637329354378225⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S01G4B0_ok :
    checkSupportSubcellSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ ⟨383279, 400000⟩ ⟨1, 1⟩ supCol3N5S01G4B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S01G4B0_bds supCol3N5Sl01_a0_eq supCol3N5Sl01_endN_eq supCol3N5Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G4B0.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 16772867344187174⟩, ⟨false, 16772867344187174⟩⟩ ⟨⟨false, 139060416564280888⟩, ⟨false, 139060416564280888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G4B0.lowPanels)) (congrArg₂ List.append supCol3N5S01G4B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G4B0.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 16772867344187174⟩, ⟨false, 16772867344187174⟩⟩ ⟨⟨false, 139060416564280888⟩, ⟨false, 139060416564280888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G4B0.lowPanels)) (congrArg₂ List.append supCol3N5S01G4B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G4B0.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 16772867344187174⟩, ⟨false, 16772867344187174⟩⟩ ⟨⟨false, 139060416564280888⟩, ⟨false, 139060416564280888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G4B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G4B0.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 16772867344187174⟩, ⟨false, 16772867344187174⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S01G4B0.highPanels)) (congrArg₂ List.append supCol3N5S01G4B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G4B0.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 16772867344187174⟩, ⟨false, 16772867344187174⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S01G4B0.highPanels)) (congrArg₂ List.append supCol3N5S01G4B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ supCol3N5S01G4B0.c ⟨⟨false, 2463530829657796388⟩, ⟨false, 2463530829657796388⟩⟩ ⟨⟨false, 2120678236921392687⟩, ⟨false, 2120678236921392687⟩⟩ ⟨⟨false, 16772867344187174⟩, ⟨false, 16772867344187174⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S01G4B0.highPanels))) = []))))))
    supCol3N5S01G4B0_fin

private theorem supCol3N5S01G4_ok :
    checkSupportHGroupSpec [5] ⟨3073, 2560⟩ ⟨1537, 1280⟩ ⟨13, 5⟩ ⟨935991131, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463530829657796388⟩ supCol3N5S01G4 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S01G4_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S01G4B0] at hsc
  cases hsc with
  | head => exact supCol3N5S01G4B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip01_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip01 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip01_head supCol3N5Strip01_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S01G0, supCol3N5S01G1, supCol3N5S01G2, supCol3N5S01G3, supCol3N5S01G4] at hgrp
  cases hgrp with
  | head => exact supCol3N5S01G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S01G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S01G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N5S01G3_ok
        | tail _ hgrp =>
          cases hgrp with
          | head => exact supCol3N5S01G4_ok
          | tail _ hgrp =>
            nomatch hgrp

end BerryEsseen
