module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Data

/-!
# Bounded-Support Prawitz Cover `6 ≤ n ≤ 7` on `[237/200, 7361/4000]` — Kernel Verification (Slice 00)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N6To7Sl00_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl00_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl00_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip00_dbase :
    computeStripDBaseHi supCol3N6To7Strip00.rhoLo supCol3N6To7Strip00.rhoHi supCol3N6To7Strip00.R
      supCol3N6To7Strip00.bRhoHiHi supCol3N6To7Strip00.bRhoLoHi supCol3N6To7Strip00.sRhoLo = some ⟨false, 2451647674627342643⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip00_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip00 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G0_head :
    checkSupportHGroupHeader ⟨759, 640⟩ supCol3N6To7S00G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G0B0_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨84321, 100000⟩ ⟨184321, 200000⟩ supCol3N6To7S00G0B0 =
      some (⟨⟨false, 2429831070122875794⟩, ⟨false, 2429831070122875794⟩⟩, ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩, ⟨⟨false, 14021400762783930⟩, ⟨false, 14021400762783930⟩⟩, ⟨⟨false, 127143912414729635⟩, ⟨false, 127143912414729635⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G0B0.c
      ⟨⟨false, 2429831070122875794⟩, ⟨false, 2429831070122875794⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 14021400762783930⟩, ⟨false, 14021400762783930⟩⟩ ⟨⟨false, 127143912414729635⟩, ⟨false, 127143912414729635⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3833, 12800⟩, [(⟨false, 21935677845566873⟩, ⟨false, 173258968251141270⟩), (⟨false, 21475945726076206⟩, ⟨false, 163003516972071232⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G0B0.c
      ⟨⟨false, 2429831070122875794⟩, ⟨false, 2429831070122875794⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 14021400762783930⟩, ⟨false, 14021400762783930⟩⟩ ⟨⟨false, 127143912414729635⟩, ⟨false, 127143912414729635⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G0B0.lowPanels =
      [some ⟨⟨3833, 12800⟩, ⟨17, 50⟩, [(⟨false, 3075474906185915⟩, ⟨false, 2309650914436819⟩), (⟨false, 2298419314910740⟩, ⟨false, 1489136924545483⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G0B0.c
      ⟨⟨false, 2429831070122875794⟩, ⟨false, 2429831070122875794⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 14021400762783930⟩, ⟨false, 14021400762783930⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G0B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨91, 128⟩, [⟨false, 4822698712064582⟩, ⟨false, 2737001217538900⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G0B0.c
      ⟨⟨false, 2429831070122875794⟩, ⟨false, 2429831070122875794⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 14021400762783930⟩, ⟨false, 14021400762783930⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G0B0.highPanels =
      [some ⟨⟨91, 128⟩, ⟨1023, 1024⟩, [⟨false, 18780053616827992⟩, ⟨false, 16680756574721064⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨84321, 100000⟩ ⟨184321, 200000⟩ supCol3N6To7S00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨3833, 12800⟩, [(⟨false, 21935677845566873⟩, ⟨false, 173258968251141270⟩), (⟨false, 21475945726076206⟩, ⟨false, 163003516972071232⟩)]⟩,
      some ⟨⟨3833, 12800⟩, ⟨17, 50⟩, [(⟨false, 3075474906185915⟩, ⟨false, 2309650914436819⟩), (⟨false, 2298419314910740⟩, ⟨false, 1489136924545483⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨91, 128⟩, [⟨false, 4822698712064582⟩, ⟨false, 2737001217538900⟩]⟩,
      some ⟨⟨91, 128⟩, ⟨1023, 1024⟩, [⟨false, 18780053616827992⟩, ⟨false, 16680756574721064⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨84321, 100000⟩ ⟨184321, 200000⟩ supCol3N6To7S00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G0B0_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G0B0.c ⟨⟨false, 2429831070122875794⟩, ⟨false, 2429831070122875794⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 14021400762783930⟩, ⟨false, 14021400762783930⟩⟩ ⟨⟨false, 127143912414729635⟩, ⟨false, 127143912414729635⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G0B0.c ⟨⟨false, 2429831070122875794⟩, ⟨false, 2429831070122875794⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 14021400762783930⟩, ⟨false, 14021400762783930⟩⟩ ⟨⟨false, 127143912414729635⟩, ⟨false, 127143912414729635⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G0B0.c ⟨⟨false, 2429831070122875794⟩, ⟨false, 2429831070122875794⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 14021400762783930⟩, ⟨false, 14021400762783930⟩⟩ ⟨⟨false, 127143912414729635⟩, ⟨false, 127143912414729635⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G0B0.c ⟨⟨false, 2429831070122875794⟩, ⟨false, 2429831070122875794⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 14021400762783930⟩, ⟨false, 14021400762783930⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G0B0.c ⟨⟨false, 2429831070122875794⟩, ⟨false, 2429831070122875794⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 14021400762783930⟩, ⟨false, 14021400762783930⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S00G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G0B0.c ⟨⟨false, 2429831070122875794⟩, ⟨false, 2429831070122875794⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 14021400762783930⟩, ⟨false, 14021400762783930⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G0B0.highPanels))) = []))))))
    supCol3N6To7S00G0B0_fin

private theorem supCol3N6To7S00G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ supCol3N6To7S00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S00G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S00G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N6To7S00G1_head :
    checkSupportHGroupHeader ⟨759, 640⟩ supCol3N6To7S00G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G1B0_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B0 =
      some (⟨⟨false, 2433434446029095885⟩, ⟨false, 2433434446029095885⟩⟩, ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩, ⟨⟨false, 10960664042727574⟩, ⟨false, 10960664042727574⟩⟩, ⟨⟨false, 112413456844061338⟩, ⟨false, 112413456844061338⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B0.c
      ⟨⟨false, 2433434446029095885⟩, ⟨false, 2433434446029095885⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 10960664042727574⟩, ⟨false, 10960664042727574⟩⟩ ⟨⟨false, 112413456844061338⟩, ⟨false, 112413456844061338⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 23798908161114368⟩, ⟨false, 175771266617736961⟩), (⟨false, 22905379647385065⟩, ⟨false, 164739710784933790⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B0.c
      ⟨⟨false, 2433434446029095885⟩, ⟨false, 2433434446029095885⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 10960664042727574⟩, ⟨false, 10960664042727574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G1B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨203, 256⟩, [⟨false, 8976899274515264⟩, ⟨false, 5980109635669285⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B0.c
      ⟨⟨false, 2433434446029095885⟩, ⟨false, 2433434446029095885⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 10960664042727574⟩, ⟨false, 10960664042727574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G1B0.highPanels =
      [some ⟨⟨203, 256⟩, ⟨1023, 1024⟩, [⟨false, 14772231827196836⟩, ⟨false, 13692619383848868⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 23798908161114368⟩, ⟨false, 175771266617736961⟩), (⟨false, 22905379647385065⟩, ⟨false, 164739710784933790⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨203, 256⟩, [⟨false, 8976899274515264⟩, ⟨false, 5980109635669285⟩]⟩,
      some ⟨⟨203, 256⟩, ⟨1023, 1024⟩, [⟨false, 14772231827196836⟩, ⟨false, 13692619383848868⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G1B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G1B0_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B0.c ⟨⟨false, 2433434446029095885⟩, ⟨false, 2433434446029095885⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 10960664042727574⟩, ⟨false, 10960664042727574⟩⟩ ⟨⟨false, 112413456844061338⟩, ⟨false, 112413456844061338⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G1B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B0.c ⟨⟨false, 2433434446029095885⟩, ⟨false, 2433434446029095885⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 10960664042727574⟩, ⟨false, 10960664042727574⟩⟩ ⟨⟨false, 112413456844061338⟩, ⟨false, 112413456844061338⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S00G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B0.c ⟨⟨false, 2433434446029095885⟩, ⟨false, 2433434446029095885⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 10960664042727574⟩, ⟨false, 10960664042727574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G1B0.highPanels)) (congrArg₂ List.append supCol3N6To7S00G1B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B0.c ⟨⟨false, 2433434446029095885⟩, ⟨false, 2433434446029095885⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 10960664042727574⟩, ⟨false, 10960664042727574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G1B0.highPanels)) (congrArg₂ List.append supCol3N6To7S00G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B0.c ⟨⟨false, 2433434446029095885⟩, ⟨false, 2433434446029095885⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 10960664042727574⟩, ⟨false, 10960664042727574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G1B0.highPanels))) = []))))))
    supCol3N6To7S00G1B0_fin

private theorem supCol3N6To7S00G1B1_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B1 =
      some (⟨⟨false, 2449202989852816935⟩, ⟨false, 2449202989852816935⟩⟩, ⟨⟨false, 2005650737311971690⟩, ⟨false, 2005650737311971690⟩⟩, ⟨⟨false, 13462509555243164⟩, ⟨false, 13462509555243164⟩⟩, ⟨⟨false, 124584175448629924⟩, ⟨false, 124584175448629924⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B1_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B1.c
      ⟨⟨false, 2449202989852816935⟩, ⟨false, 2449202989852816935⟩⟩ ⟨⟨false, 2005650737311971690⟩, ⟨false, 2005650737311971690⟩⟩ ⟨⟨false, 13462509555243164⟩, ⟨false, 13462509555243164⟩⟩ ⟨⟨false, 124584175448629924⟩, ⟨false, 124584175448629924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 14877504689435739⟩, ⟨false, 170078317800527578⟩), (⟨false, 15310001451457885⟩, ⟨false, 161777718333683727⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B1_low1 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B1.c
      ⟨⟨false, 2449202989852816935⟩, ⟨false, 2449202989852816935⟩⟩ ⟨⟨false, 2005650737311971690⟩, ⟨false, 2005650737311971690⟩⟩ ⟨⟨false, 13462509555243164⟩, ⟨false, 13462509555243164⟩⟩ ⟨⟨false, 124584175448629924⟩, ⟨false, 124584175448629924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G1B1.lowPanels =
      [some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 9128883669369981⟩, ⟨false, 10863800497755151⟩), (⟨false, 7466494712330868⟩, ⟨false, 7797471043020240⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B1_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B1.c
      ⟨⟨false, 2449202989852816935⟩, ⟨false, 2449202989852816935⟩⟩ ⟨⟨false, 2005650737311971690⟩, ⟨false, 2005650737311971690⟩⟩ ⟨⟨false, 13462509555243164⟩, ⟨false, 13462509555243164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G1B1.highPanels =
      [some ⟨⟨7, 20⟩, ⟨5535, 7168⟩, [⟨false, 6345850952960374⟩, ⟨false, 3856553772197806⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B1_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B1.c
      ⟨⟨false, 2449202989852816935⟩, ⟨false, 2449202989852816935⟩⟩ ⟨⟨false, 2005650737311971690⟩, ⟨false, 2005650737311971690⟩⟩ ⟨⟨false, 13462509555243164⟩, ⟨false, 13462509555243164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G1B1.highPanels =
      [some ⟨⟨5535, 7168⟩, ⟨1023, 1024⟩, [⟨false, 13597400459809745⟩, ⟨false, 12154305537739561⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B1_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 14877504689435739⟩, ⟨false, 170078317800527578⟩), (⟨false, 15310001451457885⟩, ⟨false, 161777718333683727⟩)]⟩,
      some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 9128883669369981⟩, ⟨false, 10863800497755151⟩), (⟨false, 7466494712330868⟩, ⟨false, 7797471043020240⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨5535, 7168⟩, [⟨false, 6345850952960374⟩, ⟨false, 3856553772197806⟩]⟩,
      some ⟨⟨5535, 7168⟩, ⟨1023, 1024⟩, [⟨false, 13597400459809745⟩, ⟨false, 12154305537739561⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G1B1_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G1B1_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B1.c ⟨⟨false, 2449202989852816935⟩, ⟨false, 2449202989852816935⟩⟩ ⟨⟨false, 2005650737311971690⟩, ⟨false, 2005650737311971690⟩⟩ ⟨⟨false, 13462509555243164⟩, ⟨false, 13462509555243164⟩⟩ ⟨⟨false, 124584175448629924⟩, ⟨false, 124584175448629924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G1B1.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G1B1_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B1.c ⟨⟨false, 2449202989852816935⟩, ⟨false, 2449202989852816935⟩⟩ ⟨⟨false, 2005650737311971690⟩, ⟨false, 2005650737311971690⟩⟩ ⟨⟨false, 13462509555243164⟩, ⟨false, 13462509555243164⟩⟩ ⟨⟨false, 124584175448629924⟩, ⟨false, 124584175448629924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G1B1.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B1.c ⟨⟨false, 2449202989852816935⟩, ⟨false, 2449202989852816935⟩⟩ ⟨⟨false, 2005650737311971690⟩, ⟨false, 2005650737311971690⟩⟩ ⟨⟨false, 13462509555243164⟩, ⟨false, 13462509555243164⟩⟩ ⟨⟨false, 124584175448629924⟩, ⟨false, 124584175448629924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B1.c ⟨⟨false, 2449202989852816935⟩, ⟨false, 2449202989852816935⟩⟩ ⟨⟨false, 2005650737311971690⟩, ⟨false, 2005650737311971690⟩⟩ ⟨⟨false, 13462509555243164⟩, ⟨false, 13462509555243164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G1B1.highPanels)) (congrArg₂ List.append supCol3N6To7S00G1B1_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B1.c ⟨⟨false, 2449202989852816935⟩, ⟨false, 2449202989852816935⟩⟩ ⟨⟨false, 2005650737311971690⟩, ⟨false, 2005650737311971690⟩⟩ ⟨⟨false, 13462509555243164⟩, ⟨false, 13462509555243164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G1B1.highPanels)) (congrArg₂ List.append supCol3N6To7S00G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B1.c ⟨⟨false, 2449202989852816935⟩, ⟨false, 2449202989852816935⟩⟩ ⟨⟨false, 2005650737311971690⟩, ⟨false, 2005650737311971690⟩⟩ ⟨⟨false, 13462509555243164⟩, ⟨false, 13462509555243164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G1B1.highPanels))) = []))))))
    supCol3N6To7S00G1B1_fin

private theorem supCol3N6To7S00G1B2_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B2 =
      some (⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩, ⟨⟨false, 1926246400322142295⟩, ⟨false, 1926246400322142295⟩⟩, ⟨⟨false, 15037572133154993⟩, ⟨false, 15037572133154993⟩⟩, ⟨⟨false, 131670574880612745⟩, ⟨false, 131670574880612745⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B2_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B2.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1926246400322142295⟩, ⟨false, 1926246400322142295⟩⟩ ⟨⟨false, 15037572133154993⟩, ⟨false, 15037572133154993⟩⟩ ⟨⟨false, 131670574880612745⟩, ⟨false, 131670574880612745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 15656259903937972⟩, ⟨false, 170078317800527578⟩), (⟨false, 16113478862483472⟩, ⟨false, 161777718333683727⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B2_low1 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B2.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1926246400322142295⟩, ⟨false, 1926246400322142295⟩⟩ ⟨⟨false, 15037572133154993⟩, ⟨false, 15037572133154993⟩⟩ ⟨⟨false, 131670574880612745⟩, ⟨false, 131670574880612745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G1B2.lowPanels =
      [some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 9058415950436350⟩, ⟨false, 10798157903789927⟩), (⟨false, 7312653096901958⟩, ⟨false, 7728856669842389⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B2_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B2.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1926246400322142295⟩, ⟨false, 1926246400322142295⟩⟩ ⟨⟨false, 15037572133154993⟩, ⟨false, 15037572133154993⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G1B2.highPanels =
      [some ⟨⟨7, 20⟩, ⟨21, 32⟩, [⟨false, 2651820738962702⟩, ⟨false, 1371387423772665⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B2_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B2.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1926246400322142295⟩, ⟨false, 1926246400322142295⟩⟩ ⟨⟨false, 15037572133154993⟩, ⟨false, 15037572133154993⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G1B2.highPanels =
      [some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 16690233017114212⟩, ⟨false, 14274009061366802⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B2_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 15656259903937972⟩, ⟨false, 170078317800527578⟩), (⟨false, 16113478862483472⟩, ⟨false, 161777718333683727⟩)]⟩,
      some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 9058415950436350⟩, ⟨false, 10798157903789927⟩), (⟨false, 7312653096901958⟩, ⟨false, 7728856669842389⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨21, 32⟩, [⟨false, 2651820738962702⟩, ⟨false, 1371387423772665⟩]⟩,
      some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 16690233017114212⟩, ⟨false, 14274009061366802⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G1B2_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G1B2_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B2.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1926246400322142295⟩, ⟨false, 1926246400322142295⟩⟩ ⟨⟨false, 15037572133154993⟩, ⟨false, 15037572133154993⟩⟩ ⟨⟨false, 131670574880612745⟩, ⟨false, 131670574880612745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G1B2.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G1B2_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B2.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1926246400322142295⟩, ⟨false, 1926246400322142295⟩⟩ ⟨⟨false, 15037572133154993⟩, ⟨false, 15037572133154993⟩⟩ ⟨⟨false, 131670574880612745⟩, ⟨false, 131670574880612745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G1B2.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B2.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1926246400322142295⟩, ⟨false, 1926246400322142295⟩⟩ ⟨⟨false, 15037572133154993⟩, ⟨false, 15037572133154993⟩⟩ ⟨⟨false, 131670574880612745⟩, ⟨false, 131670574880612745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B2.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1926246400322142295⟩, ⟨false, 1926246400322142295⟩⟩ ⟨⟨false, 15037572133154993⟩, ⟨false, 15037572133154993⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G1B2.highPanels)) (congrArg₂ List.append supCol3N6To7S00G1B2_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B2.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1926246400322142295⟩, ⟨false, 1926246400322142295⟩⟩ ⟨⟨false, 15037572133154993⟩, ⟨false, 15037572133154993⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G1B2.highPanels)) (congrArg₂ List.append supCol3N6To7S00G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B2.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1926246400322142295⟩, ⟨false, 1926246400322142295⟩⟩ ⟨⟨false, 15037572133154993⟩, ⟨false, 15037572133154993⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G1B2.highPanels))) = []))))))
    supCol3N6To7S00G1B2_fin

private theorem supCol3N6To7S00G1B3_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B3 =
      some (⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩, ⟨⟨false, 1853250451914037910⟩, ⟨false, 1853250451914037910⟩⟩, ⟨⟨false, 15898472296758859⟩, ⟨false, 15898472296758859⟩⟩, ⟨⟨false, 135387187729598320⟩, ⟨false, 135387187729598320⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B3_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B3.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1853250451914037910⟩, ⟨false, 1853250451914037910⟩⟩ ⟨⟨false, 15898472296758859⟩, ⟨false, 15898472296758859⟩⟩ ⟨⟨false, 135387187729598320⟩, ⟨false, 135387187729598320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨117, 640⟩, [(⟨false, 8800004870863077⟩, ⟨false, 151086273970662698⟩), (⟨false, 9521199478989999⟩, ⟨false, 145964123378703392⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B3_low1 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B3.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1853250451914037910⟩, ⟨false, 1853250451914037910⟩⟩ ⟨⟨false, 15898472296758859⟩, ⟨false, 15898472296758859⟩⟩ ⟨⟨false, 135387187729598320⟩, ⟨false, 135387187729598320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G1B3.lowPanels =
      [some ⟨⟨117, 640⟩, ⟨7, 20⟩, [(⟨false, 16168913824124850⟩, ⟨false, 29752907671769020⟩), (⟨false, 14095515998533753⟩, ⟨false, 23501517096695799⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B3_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B3.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1853250451914037910⟩, ⟨false, 1853250451914037910⟩⟩ ⟨⟨false, 15898472296758859⟩, ⟨false, 15898472296758859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G1B3.highPanels =
      [some ⟨⟨7, 20⟩, ⟨8143, 12800⟩, [⟨false, 2365079039803070⟩, ⟨false, 1186305659250472⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B3_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B3.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1853250451914037910⟩, ⟨false, 1853250451914037910⟩⟩ ⟨⟨false, 15898472296758859⟩, ⟨false, 15898472296758859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G1B3.highPanels =
      [some ⟨⟨8143, 12800⟩, ⟨1023, 1024⟩, [⟨false, 16847352898085888⟩, ⟨false, 14357976859712286⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B3_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨117, 640⟩, [(⟨false, 8800004870863077⟩, ⟨false, 151086273970662698⟩), (⟨false, 9521199478989999⟩, ⟨false, 145964123378703392⟩)]⟩,
      some ⟨⟨117, 640⟩, ⟨7, 20⟩, [(⟨false, 16168913824124850⟩, ⟨false, 29752907671769020⟩), (⟨false, 14095515998533753⟩, ⟨false, 23501517096695799⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨8143, 12800⟩, [⟨false, 2365079039803070⟩, ⟨false, 1186305659250472⟩]⟩,
      some ⟨⟨8143, 12800⟩, ⟨1023, 1024⟩, [⟨false, 16847352898085888⟩, ⟨false, 14357976859712286⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G1B3_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G1B3_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B3.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1853250451914037910⟩, ⟨false, 1853250451914037910⟩⟩ ⟨⟨false, 15898472296758859⟩, ⟨false, 15898472296758859⟩⟩ ⟨⟨false, 135387187729598320⟩, ⟨false, 135387187729598320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G1B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G1B3_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B3.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1853250451914037910⟩, ⟨false, 1853250451914037910⟩⟩ ⟨⟨false, 15898472296758859⟩, ⟨false, 15898472296758859⟩⟩ ⟨⟨false, 135387187729598320⟩, ⟨false, 135387187729598320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G1B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B3.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1853250451914037910⟩, ⟨false, 1853250451914037910⟩⟩ ⟨⟨false, 15898472296758859⟩, ⟨false, 15898472296758859⟩⟩ ⟨⟨false, 135387187729598320⟩, ⟨false, 135387187729598320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B3.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1853250451914037910⟩, ⟨false, 1853250451914037910⟩⟩ ⟨⟨false, 15898472296758859⟩, ⟨false, 15898472296758859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G1B3.highPanels)) (congrArg₂ List.append supCol3N6To7S00G1B3_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B3.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1853250451914037910⟩, ⟨false, 1853250451914037910⟩⟩ ⟨⟨false, 15898472296758859⟩, ⟨false, 15898472296758859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G1B3.highPanels)) (congrArg₂ List.append supCol3N6To7S00G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B3.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1853250451914037910⟩, ⟨false, 1853250451914037910⟩⟩ ⟨⟨false, 15898472296758859⟩, ⟨false, 15898472296758859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G1B3.highPanels))) = []))))))
    supCol3N6To7S00G1B3_fin

private theorem supCol3N6To7S00G1B4_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B4 =
      some (⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩, ⟨⟨false, 1807502649632322799⟩, ⟨false, 1807502649632322799⟩⟩, ⟨⟨false, 16346159664663459⟩, ⟨false, 16346159664663459⟩⟩, ⟨⟨false, 137280147855134351⟩, ⟨false, 137280147855134351⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B4_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B4.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1807502649632322799⟩, ⟨false, 1807502649632322799⟩⟩ ⟨⟨false, 16346159664663459⟩, ⟨false, 16346159664663459⟩⟩ ⟨⟨false, 137280147855134351⟩, ⟨false, 137280147855134351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4725784396908515⟩, ⟨false, 129630625202727502⟩), (⟨false, 5260959920929300⟩, ⟨false, 126681906639906031⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B4_low1 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B4.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1807502649632322799⟩, ⟨false, 1807502649632322799⟩⟩ ⟨⟨false, 16346159664663459⟩, ⟨false, 16346159664663459⟩⟩ ⟨⟨false, 137280147855134351⟩, ⟨false, 137280147855134351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G1B4.lowPanels =
      [some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 17499412737864138⟩, ⟨false, 48796832784040529⟩), (⟨false, 16376951348111903⟩, ⟨false, 41221646198274441⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B4_low2 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B4.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1807502649632322799⟩, ⟨false, 1807502649632322799⟩⟩ ⟨⟨false, 16346159664663459⟩, ⟨false, 16346159664663459⟩⟩ ⟨⟨false, 137280147855134351⟩, ⟨false, 137280147855134351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S00G1B4.lowPanels =
      [some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 2961403395995866⟩, ⟨false, 2396429892951116⟩), (⟨false, 2158778934989515⟩, ⟨false, 1542493003319445⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B4_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B4.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1807502649632322799⟩, ⟨false, 1807502649632322799⟩⟩ ⟨⟨false, 16346159664663459⟩, ⟨false, 16346159664663459⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G1B4.highPanels =
      [some ⟨⟨7, 20⟩, ⟨331, 560⟩, [⟨false, 2060995773535991⟩, ⟨false, 1024313250359388⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B4_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B4.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1807502649632322799⟩, ⟨false, 1807502649632322799⟩⟩ ⟨⟨false, 16346159664663459⟩, ⟨false, 16346159664663459⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G1B4.highPanels =
      [some ⟨⟨331, 560⟩, ⟨2903, 3584⟩, [⟨false, 5458699729341763⟩, ⟨false, 3843040519401564⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B4_high2 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B4.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1807502649632322799⟩, ⟨false, 1807502649632322799⟩⟩ ⟨⟨false, 16346159664663459⟩, ⟨false, 16346159664663459⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S00G1B4.highPanels =
      [some ⟨⟨2903, 3584⟩, ⟨1023, 1024⟩, [⟨false, 11485789852622908⟩, ⟨false, 10497085968413697⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B4_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4725784396908515⟩, ⟨false, 129630625202727502⟩), (⟨false, 5260959920929300⟩, ⟨false, 126681906639906031⟩)]⟩,
      some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 17499412737864138⟩, ⟨false, 48796832784040529⟩), (⟨false, 16376951348111903⟩, ⟨false, 41221646198274441⟩)]⟩,
      some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 2961403395995866⟩, ⟨false, 2396429892951116⟩), (⟨false, 2158778934989515⟩, ⟨false, 1542493003319445⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨331, 560⟩, [⟨false, 2060995773535991⟩, ⟨false, 1024313250359388⟩]⟩,
      some ⟨⟨331, 560⟩, ⟨2903, 3584⟩, [⟨false, 5458699729341763⟩, ⟨false, 3843040519401564⟩]⟩,
      some ⟨⟨2903, 3584⟩, ⟨1023, 1024⟩, [⟨false, 11485789852622908⟩, ⟨false, 10497085968413697⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G1B4_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G1B4_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1807502649632322799⟩, ⟨false, 1807502649632322799⟩⟩ ⟨⟨false, 16346159664663459⟩, ⟨false, 16346159664663459⟩⟩ ⟨⟨false, 137280147855134351⟩, ⟨false, 137280147855134351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G1B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G1B4_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1807502649632322799⟩, ⟨false, 1807502649632322799⟩⟩ ⟨⟨false, 16346159664663459⟩, ⟨false, 16346159664663459⟩⟩ ⟨⟨false, 137280147855134351⟩, ⟨false, 137280147855134351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G1B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G1B4_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1807502649632322799⟩, ⟨false, 1807502649632322799⟩⟩ ⟨⟨false, 16346159664663459⟩, ⟨false, 16346159664663459⟩⟩ ⟨⟨false, 137280147855134351⟩, ⟨false, 137280147855134351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S00G1B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G1B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1807502649632322799⟩, ⟨false, 1807502649632322799⟩⟩ ⟨⟨false, 16346159664663459⟩, ⟨false, 16346159664663459⟩⟩ ⟨⟨false, 137280147855134351⟩, ⟨false, 137280147855134351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S00G1B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1807502649632322799⟩, ⟨false, 1807502649632322799⟩⟩ ⟨⟨false, 16346159664663459⟩, ⟨false, 16346159664663459⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G1B4.highPanels)) (congrArg₂ List.append supCol3N6To7S00G1B4_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1807502649632322799⟩, ⟨false, 1807502649632322799⟩⟩ ⟨⟨false, 16346159664663459⟩, ⟨false, 16346159664663459⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G1B4.highPanels)) (congrArg₂ List.append supCol3N6To7S00G1B4_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1807502649632322799⟩, ⟨false, 1807502649632322799⟩⟩ ⟨⟨false, 16346159664663459⟩, ⟨false, 16346159664663459⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S00G1B4.highPanels)) (congrArg₂ List.append supCol3N6To7S00G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1807502649632322799⟩, ⟨false, 1807502649632322799⟩⟩ ⟨⟨false, 16346159664663459⟩, ⟨false, 16346159664663459⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S00G1B4.highPanels))) = []))))))))
    supCol3N6To7S00G1B4_fin

private theorem supCol3N6To7S00G1B5_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B5 =
      some (⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩, ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩, ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩, ⟨⟨false, 138810856435815875⟩, ⟨false, 138810856435815875⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B5_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 138810856435815875⟩, ⟨false, 138810856435815875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G1B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1497, 20480⟩, [(⟨false, 777951832409995⟩, ⟨false, 76760398111961205⟩), (⟨false, 895845149510637⟩, ⟨false, 76221300483480398⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B5_low1 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 138810856435815875⟩, ⟨false, 138810856435815875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G1B5.lowPanels =
      [some ⟨⟨1497, 20480⟩, ⟨2193, 10240⟩, [(⟨false, 11737477376857028⟩, ⟨false, 85486060268699238⟩), (⟨false, 12289832760386641⟩, ⟨false, 79229860619584385⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B5_low2 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 138810856435815875⟩, ⟨false, 138810856435815875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S00G1B5.lowPanels =
      [some ⟨⟨2193, 10240⟩, ⟨1241, 4096⟩, [(⟨false, 9455567032784133⟩, ⟨false, 15732983081623657⟩), (⟨false, 8283295697318284⟩, ⟨false, 12142760624418560⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B5_low3 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 138810856435815875⟩, ⟨false, 138810856435815875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supCol3N6To7S00G1B5.lowPanels =
      [some ⟨⟨1241, 4096⟩, ⟨7, 20⟩, [(⟨false, 3341435825496639⟩, ⟨false, 2831292800518572⟩), (⟨false, 2442650368374484⟩, ⟨false, 1837736329147178⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B5_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G1B5.highPanels =
      [some ⟨⟨7, 20⟩, ⟨1493, 2800⟩, [⟨false, 1846509827018862⟩, ⟨false, 924875621352882⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B5_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G1B5.highPanels =
      [some ⟨⟨1493, 2800⟩, ⟨691, 1024⟩, [⟨false, 703470247011565⟩, ⟨false, 338993644114522⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B5_high2 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S00G1B5.highPanels =
      [some ⟨⟨691, 1024⟩, ⟨26205, 28672⟩, [⟨false, 12805167089016240⟩, ⟨false, 10574954707492299⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B5_high3 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supCol3N6To7S00G1B5.highPanels =
      [some ⟨⟨26205, 28672⟩, ⟨1023, 1024⟩, [⟨false, 3548057567473725⟩, ⟨false, 3441688109909739⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G1B5_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1497, 20480⟩, [(⟨false, 777951832409995⟩, ⟨false, 76760398111961205⟩), (⟨false, 895845149510637⟩, ⟨false, 76221300483480398⟩)]⟩,
      some ⟨⟨1497, 20480⟩, ⟨2193, 10240⟩, [(⟨false, 11737477376857028⟩, ⟨false, 85486060268699238⟩), (⟨false, 12289832760386641⟩, ⟨false, 79229860619584385⟩)]⟩,
      some ⟨⟨2193, 10240⟩, ⟨1241, 4096⟩, [(⟨false, 9455567032784133⟩, ⟨false, 15732983081623657⟩), (⟨false, 8283295697318284⟩, ⟨false, 12142760624418560⟩)]⟩,
      some ⟨⟨1241, 4096⟩, ⟨7, 20⟩, [(⟨false, 3341435825496639⟩, ⟨false, 2831292800518572⟩), (⟨false, 2442650368374484⟩, ⟨false, 1837736329147178⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨1493, 2800⟩, [⟨false, 1846509827018862⟩, ⟨false, 924875621352882⟩]⟩,
      some ⟨⟨1493, 2800⟩, ⟨691, 1024⟩, [⟨false, 703470247011565⟩, ⟨false, 338993644114522⟩]⟩,
      some ⟨⟨691, 1024⟩, ⟨26205, 28672⟩, [⟨false, 12805167089016240⟩, ⟨false, 10574954707492299⟩]⟩,
      some ⟨⟨26205, 28672⟩, ⟨1023, 1024⟩, [⟨false, 3548057567473725⟩, ⟨false, 3441688109909739⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G1B5_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨184321, 200000⟩ ⟨752963, 800000⟩ supCol3N6To7S00G1B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G1B5_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 138810856435815875⟩, ⟨false, 138810856435815875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G1B5.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G1B5_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 138810856435815875⟩, ⟨false, 138810856435815875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G1B5.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G1B5_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 138810856435815875⟩, ⟨false, 138810856435815875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S00G1B5.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G1B5_low2 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 138810856435815875⟩, ⟨false, 138810856435815875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (supCol3N6To7S00G1B5.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G1B5_low3 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 138810856435815875⟩, ⟨false, 138810856435815875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 (supCol3N6To7S00G1B5.lowPanels))) = []))))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G1B5.highPanels)) (congrArg₂ List.append supCol3N6To7S00G1B5_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G1B5.highPanels)) (congrArg₂ List.append supCol3N6To7S00G1B5_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S00G1B5.highPanels)) (congrArg₂ List.append supCol3N6To7S00G1B5_high2 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (supCol3N6To7S00G1B5.highPanels)) (congrArg₂ List.append supCol3N6To7S00G1B5_high3 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G1B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1789580095215743825⟩, ⟨false, 1789580095215743825⟩⟩ ⟨⟨false, 16712719632214113⟩, ⟨false, 16712719632214113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 (supCol3N6To7S00G1B5.highPanels))) = []))))))))))
    supCol3N6To7S00G1B5_fin

private theorem supCol3N6To7S00G1_ok :
    checkSupportHGroupSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ supCol3N6To7S00G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S00G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S00G1B0, supCol3N6To7S00G1B1, supCol3N6To7S00G1B2, supCol3N6To7S00G1B3, supCol3N6To7S00G1B4, supCol3N6To7S00G1B5] at hsc
  cases hsc with
  | head => exact supCol3N6To7S00G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N6To7S00G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N6To7S00G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N6To7S00G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N6To7S00G1B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N6To7S00G1B5_ok
            | tail _ hsc =>
              nomatch hsc

private theorem supCol3N6To7S00G2_head :
    checkSupportHGroupHeader ⟨759, 640⟩ supCol3N6To7S00G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G2B0_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B0 =
      some (⟨⟨false, 2429677145168491327⟩, ⟨false, 2429677145168491327⟩⟩, ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩, ⟨⟨false, 11623703305786709⟩, ⟨false, 11623703305786709⟩⟩, ⟨⟨false, 115763627726549732⟩, ⟨false, 115763627726549732⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B0.c
      ⟨⟨false, 2429677145168491327⟩, ⟨false, 2429677145168491327⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 11623703305786709⟩, ⟨false, 11623703305786709⟩⟩ ⟨⟨false, 115763627726549732⟩, ⟨false, 115763627726549732⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 24407553052249803⟩, ⟨false, 175771266617736961⟩), (⟨false, 23496739062391446⟩, ⟨false, 164739710784933790⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B0.c
      ⟨⟨false, 2429677145168491327⟩, ⟨false, 2429677145168491327⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 11623703305786709⟩, ⟨false, 11623703305786709⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G2B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨2843, 3584⟩, [⟨false, 9143661066623345⟩, ⟨false, 6086288767144284⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B0.c
      ⟨⟨false, 2429677145168491327⟩, ⟨false, 2429677145168491327⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 11623703305786709⟩, ⟨false, 11623703305786709⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G2B0.highPanels =
      [some ⟨⟨2843, 3584⟩, ⟨1023, 1024⟩, [⟨false, 14596086599397177⟩, ⟨false, 13512327450361647⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 24407553052249803⟩, ⟨false, 175771266617736961⟩), (⟨false, 23496739062391446⟩, ⟨false, 164739710784933790⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨2843, 3584⟩, [⟨false, 9143661066623345⟩, ⟨false, 6086288767144284⟩]⟩,
      some ⟨⟨2843, 3584⟩, ⟨1023, 1024⟩, [⟨false, 14596086599397177⟩, ⟨false, 13512327450361647⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G2B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G2B0_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B0.c ⟨⟨false, 2429677145168491327⟩, ⟨false, 2429677145168491327⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 11623703305786709⟩, ⟨false, 11623703305786709⟩⟩ ⟨⟨false, 115763627726549732⟩, ⟨false, 115763627726549732⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G2B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B0.c ⟨⟨false, 2429677145168491327⟩, ⟨false, 2429677145168491327⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 11623703305786709⟩, ⟨false, 11623703305786709⟩⟩ ⟨⟨false, 115763627726549732⟩, ⟨false, 115763627726549732⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S00G2B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B0.c ⟨⟨false, 2429677145168491327⟩, ⟨false, 2429677145168491327⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 11623703305786709⟩, ⟨false, 11623703305786709⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G2B0.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B0.c ⟨⟨false, 2429677145168491327⟩, ⟨false, 2429677145168491327⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 11623703305786709⟩, ⟨false, 11623703305786709⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G2B0.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B0.c ⟨⟨false, 2429677145168491327⟩, ⟨false, 2429677145168491327⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 11623703305786709⟩, ⟨false, 11623703305786709⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G2B0.highPanels))) = []))))))
    supCol3N6To7S00G2B0_fin

private theorem supCol3N6To7S00G2B1_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B1 =
      some (⟨⟨false, 2445330241400298701⟩, ⟨false, 2445330241400298701⟩⟩, ⟨⟨false, 2032080215066213112⟩, ⟨false, 2032080215066213112⟩⟩, ⟨⟨false, 14032590482231270⟩, ⟨false, 14032590482231270⟩⟩, ⟨⟨false, 127194635627080580⟩, ⟨false, 127194635627080580⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B1_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B1.c
      ⟨⟨false, 2445330241400298701⟩, ⟨false, 2445330241400298701⟩⟩ ⟨⟨false, 2032080215066213112⟩, ⟨false, 2032080215066213112⟩⟩ ⟨⟨false, 14032590482231270⟩, ⟨false, 14032590482231270⟩⟩ ⟨⟨false, 127194635627080580⟩, ⟨false, 127194635627080580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G2B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1657, 6400⟩, [(⟨false, 17440558186731637⟩, ⟨false, 169629805004216195⟩), (⟨false, 17675832836036041⟩, ⟨false, 160684466172514085⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B1_low1 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B1.c
      ⟨⟨false, 2445330241400298701⟩, ⟨false, 2445330241400298701⟩⟩ ⟨⟨false, 2032080215066213112⟩, ⟨false, 2032080215066213112⟩⟩ ⟨⟨false, 14032590482231270⟩, ⟨false, 14032590482231270⟩⟩ ⟨⟨false, 127194635627080580⟩, ⟨false, 127194635627080580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G2B1.lowPanels =
      [some ⟨⟨1657, 6400⟩, ⟨17, 50⟩, [(⟨false, 7144500317848338⟩, ⟨false, 7123560556191851⟩), (⟨false, 5710319649956607⟩, ⟨false, 4953946265926380⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B1_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B1.c
      ⟨⟨false, 2445330241400298701⟩, ⟨false, 2445330241400298701⟩⟩ ⟨⟨false, 2032080215066213112⟩, ⟨false, 2032080215066213112⟩⟩ ⟨⟨false, 14032590482231270⟩, ⟨false, 14032590482231270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G2B1.highPanels =
      [some ⟨⟨17, 50⟩, ⟨367, 512⟩, [⟨false, 4955475008998071⟩, ⟨false, 2817005673842672⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B1_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B1.c
      ⟨⟨false, 2445330241400298701⟩, ⟨false, 2445330241400298701⟩⟩ ⟨⟨false, 2032080215066213112⟩, ⟨false, 2032080215066213112⟩⟩ ⟨⟨false, 14032590482231270⟩, ⟨false, 14032590482231270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G2B1.highPanels =
      [some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 18533435163588402⟩, ⟨false, 16480002710245239⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B1_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1657, 6400⟩, [(⟨false, 17440558186731637⟩, ⟨false, 169629805004216195⟩), (⟨false, 17675832836036041⟩, ⟨false, 160684466172514085⟩)]⟩,
      some ⟨⟨1657, 6400⟩, ⟨17, 50⟩, [(⟨false, 7144500317848338⟩, ⟨false, 7123560556191851⟩), (⟨false, 5710319649956607⟩, ⟨false, 4953946265926380⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨367, 512⟩, [⟨false, 4955475008998071⟩, ⟨false, 2817005673842672⟩]⟩,
      some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 18533435163588402⟩, ⟨false, 16480002710245239⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G2B1_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G2B1_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B1.c ⟨⟨false, 2445330241400298701⟩, ⟨false, 2445330241400298701⟩⟩ ⟨⟨false, 2032080215066213112⟩, ⟨false, 2032080215066213112⟩⟩ ⟨⟨false, 14032590482231270⟩, ⟨false, 14032590482231270⟩⟩ ⟨⟨false, 127194635627080580⟩, ⟨false, 127194635627080580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G2B1.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B1_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B1.c ⟨⟨false, 2445330241400298701⟩, ⟨false, 2445330241400298701⟩⟩ ⟨⟨false, 2032080215066213112⟩, ⟨false, 2032080215066213112⟩⟩ ⟨⟨false, 14032590482231270⟩, ⟨false, 14032590482231270⟩⟩ ⟨⟨false, 127194635627080580⟩, ⟨false, 127194635627080580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G2B1.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B1.c ⟨⟨false, 2445330241400298701⟩, ⟨false, 2445330241400298701⟩⟩ ⟨⟨false, 2032080215066213112⟩, ⟨false, 2032080215066213112⟩⟩ ⟨⟨false, 14032590482231270⟩, ⟨false, 14032590482231270⟩⟩ ⟨⟨false, 127194635627080580⟩, ⟨false, 127194635627080580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G2B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B1.c ⟨⟨false, 2445330241400298701⟩, ⟨false, 2445330241400298701⟩⟩ ⟨⟨false, 2032080215066213112⟩, ⟨false, 2032080215066213112⟩⟩ ⟨⟨false, 14032590482231270⟩, ⟨false, 14032590482231270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G2B1.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B1_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B1.c ⟨⟨false, 2445330241400298701⟩, ⟨false, 2445330241400298701⟩⟩ ⟨⟨false, 2032080215066213112⟩, ⟨false, 2032080215066213112⟩⟩ ⟨⟨false, 14032590482231270⟩, ⟨false, 14032590482231270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G2B1.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B1.c ⟨⟨false, 2445330241400298701⟩, ⟨false, 2445330241400298701⟩⟩ ⟨⟨false, 2032080215066213112⟩, ⟨false, 2032080215066213112⟩⟩ ⟨⟨false, 14032590482231270⟩, ⟨false, 14032590482231270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G2B1.highPanels))) = []))))))
    supCol3N6To7S00G2B1_fin

private theorem supCol3N6To7S00G2B2_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B2 =
      some (⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩, ⟨⟨false, 1959889470922133606⟩, ⟨false, 1959889470922133606⟩⟩, ⟨⟨false, 15550052927326873⟩, ⟨false, 15550052927326873⟩⟩, ⟨⟨false, 133895445843724662⟩, ⟨false, 133895445843724662⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B2_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B2.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1959889470922133606⟩, ⟨false, 1959889470922133606⟩⟩ ⟨⟨false, 15550052927326873⟩, ⟨false, 15550052927326873⟩⟩ ⟨⟨false, 133895445843724662⟩, ⟨false, 133895445843724662⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G2B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨115, 512⟩, [(⟨false, 13477895106448535⟩, ⟨false, 165220422505419699⟩), (⟨false, 14110906054713926⟩, ⟨false, 157903375387006310⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B2_low1 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B2.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1959889470922133606⟩, ⟨false, 1959889470922133606⟩⟩ ⟨⟨false, 15550052927326873⟩, ⟨false, 15550052927326873⟩⟩ ⟨⟨false, 133895445843724662⟩, ⟨false, 133895445843724662⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G2B2.lowPanels =
      [some ⟨⟨115, 512⟩, ⟨7, 20⟩, [(⟨false, 11420699984000649⟩, ⟨false, 15642903370887861⟩), (⟨false, 9493922344984825⟩, ⟨false, 11588531164592046⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B2_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B2.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1959889470922133606⟩, ⟨false, 1959889470922133606⟩⟩ ⟨⟨false, 15550052927326873⟩, ⟨false, 15550052927326873⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G2B2.highPanels =
      [some ⟨⟨7, 20⟩, ⟨167, 256⟩, [⟨false, 2507234394712280⟩, ⟨false, 1271947897423541⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B2_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B2.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1959889470922133606⟩, ⟨false, 1959889470922133606⟩⟩ ⟨⟨false, 15550052927326873⟩, ⟨false, 15550052927326873⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G2B2.highPanels =
      [some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 16723073754396759⟩, ⟨false, 14291066305910701⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B2_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨115, 512⟩, [(⟨false, 13477895106448535⟩, ⟨false, 165220422505419699⟩), (⟨false, 14110906054713926⟩, ⟨false, 157903375387006310⟩)]⟩,
      some ⟨⟨115, 512⟩, ⟨7, 20⟩, [(⟨false, 11420699984000649⟩, ⟨false, 15642903370887861⟩), (⟨false, 9493922344984825⟩, ⟨false, 11588531164592046⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨167, 256⟩, [⟨false, 2507234394712280⟩, ⟨false, 1271947897423541⟩]⟩,
      some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 16723073754396759⟩, ⟨false, 14291066305910701⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G2B2_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G2B2_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B2.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1959889470922133606⟩, ⟨false, 1959889470922133606⟩⟩ ⟨⟨false, 15550052927326873⟩, ⟨false, 15550052927326873⟩⟩ ⟨⟨false, 133895445843724662⟩, ⟨false, 133895445843724662⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G2B2.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B2_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B2.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1959889470922133606⟩, ⟨false, 1959889470922133606⟩⟩ ⟨⟨false, 15550052927326873⟩, ⟨false, 15550052927326873⟩⟩ ⟨⟨false, 133895445843724662⟩, ⟨false, 133895445843724662⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G2B2.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B2.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1959889470922133606⟩, ⟨false, 1959889470922133606⟩⟩ ⟨⟨false, 15550052927326873⟩, ⟨false, 15550052927326873⟩⟩ ⟨⟨false, 133895445843724662⟩, ⟨false, 133895445843724662⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G2B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B2.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1959889470922133606⟩, ⟨false, 1959889470922133606⟩⟩ ⟨⟨false, 15550052927326873⟩, ⟨false, 15550052927326873⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G2B2.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B2_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B2.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1959889470922133606⟩, ⟨false, 1959889470922133606⟩⟩ ⟨⟨false, 15550052927326873⟩, ⟨false, 15550052927326873⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G2B2.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B2.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1959889470922133606⟩, ⟨false, 1959889470922133606⟩⟩ ⟨⟨false, 15550052927326873⟩, ⟨false, 15550052927326873⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G2B2.highPanels))) = []))))))
    supCol3N6To7S00G2B2_fin

private theorem supCol3N6To7S00G2B3_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B3 =
      some (⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩, ⟨⟨false, 1892168150282274921⟩, ⟨false, 1892168150282274921⟩⟩, ⟨⟨false, 16379795954424944⟩, ⟨false, 16379795954424944⟩⟩, ⟨⟨false, 137421319295547267⟩, ⟨false, 137421319295547267⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B3_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B3.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1892168150282274921⟩, ⟨false, 1892168150282274921⟩⟩ ⟨⟨false, 16379795954424944⟩, ⟨false, 16379795954424944⟩⟩ ⟨⟨false, 137421319295547267⟩, ⟨false, 137421319295547267⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G2B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1337, 10240⟩, [(⟨false, 3871758776332368⟩, ⟨false, 122969710813225603⟩), (⟨false, 4337900698193793⟩, ⟨false, 120508939994914428⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B3_low1 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B3.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1892168150282274921⟩, ⟨false, 1892168150282274921⟩⟩ ⟨⟨false, 16379795954424944⟩, ⟨false, 16379795954424944⟩⟩ ⟨⟨false, 137421319295547267⟩, ⟨false, 137421319295547267⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G2B3.lowPanels =
      [some ⟨⟨1337, 10240⟩, ⟨3049, 10240⟩, [(⟨false, 17483945872233754⟩, ⟨false, 54544843378111632⟩), (⟨false, 16625318381352647⟩, ⟨false, 46768790656823141⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B3_low2 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B3.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1892168150282274921⟩, ⟨false, 1892168150282274921⟩⟩ ⟨⟨false, 16379795954424944⟩, ⟨false, 16379795954424944⟩⟩ ⟨⟨false, 137421319295547267⟩, ⟨false, 137421319295547267⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S00G2B3.lowPanels =
      [some ⟨⟨3049, 10240⟩, ⟨7, 20⟩, [(⟨false, 3863181507886689⟩, ⟨false, 3307525414855992⟩), (⟨false, 2863360247361340⟩, ⟨false, 2166210641242045⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B3_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B3.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1892168150282274921⟩, ⟨false, 1892168150282274921⟩⟩ ⟨⟨false, 16379795954424944⟩, ⟨false, 16379795954424944⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G2B3.highPanels =
      [some ⟨⟨7, 20⟩, ⟨407, 700⟩, [⟨false, 2050186142387151⟩, ⟨false, 1026341287544287⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B3_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B3.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1892168150282274921⟩, ⟨false, 1892168150282274921⟩⟩ ⟨⟨false, 16379795954424944⟩, ⟨false, 16379795954424944⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G2B3.highPanels =
      [some ⟨⟨407, 700⟩, ⟨47, 64⟩, [⟨false, 1810499734865357⟩, ⟨false, 1065552318538978⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B3_high2 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B3.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1892168150282274921⟩, ⟨false, 1892168150282274921⟩⟩ ⟨⟨false, 16379795954424944⟩, ⟨false, 16379795954424944⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S00G2B3.highPanels =
      [some ⟨⟨47, 64⟩, ⟨1023, 1024⟩, [⟨false, 15117437496837766⟩, ⟨false, 13242671821216520⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B3_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1337, 10240⟩, [(⟨false, 3871758776332368⟩, ⟨false, 122969710813225603⟩), (⟨false, 4337900698193793⟩, ⟨false, 120508939994914428⟩)]⟩,
      some ⟨⟨1337, 10240⟩, ⟨3049, 10240⟩, [(⟨false, 17483945872233754⟩, ⟨false, 54544843378111632⟩), (⟨false, 16625318381352647⟩, ⟨false, 46768790656823141⟩)]⟩,
      some ⟨⟨3049, 10240⟩, ⟨7, 20⟩, [(⟨false, 3863181507886689⟩, ⟨false, 3307525414855992⟩), (⟨false, 2863360247361340⟩, ⟨false, 2166210641242045⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨407, 700⟩, [⟨false, 2050186142387151⟩, ⟨false, 1026341287544287⟩]⟩,
      some ⟨⟨407, 700⟩, ⟨47, 64⟩, [⟨false, 1810499734865357⟩, ⟨false, 1065552318538978⟩]⟩,
      some ⟨⟨47, 64⟩, ⟨1023, 1024⟩, [⟨false, 15117437496837766⟩, ⟨false, 13242671821216520⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G2B3_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G2B3_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B3.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1892168150282274921⟩, ⟨false, 1892168150282274921⟩⟩ ⟨⟨false, 16379795954424944⟩, ⟨false, 16379795954424944⟩⟩ ⟨⟨false, 137421319295547267⟩, ⟨false, 137421319295547267⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G2B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B3_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B3.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1892168150282274921⟩, ⟨false, 1892168150282274921⟩⟩ ⟨⟨false, 16379795954424944⟩, ⟨false, 16379795954424944⟩⟩ ⟨⟨false, 137421319295547267⟩, ⟨false, 137421319295547267⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G2B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B3_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B3.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1892168150282274921⟩, ⟨false, 1892168150282274921⟩⟩ ⟨⟨false, 16379795954424944⟩, ⟨false, 16379795954424944⟩⟩ ⟨⟨false, 137421319295547267⟩, ⟨false, 137421319295547267⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S00G2B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B3_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B3.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1892168150282274921⟩, ⟨false, 1892168150282274921⟩⟩ ⟨⟨false, 16379795954424944⟩, ⟨false, 16379795954424944⟩⟩ ⟨⟨false, 137421319295547267⟩, ⟨false, 137421319295547267⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S00G2B3.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B3.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1892168150282274921⟩, ⟨false, 1892168150282274921⟩⟩ ⟨⟨false, 16379795954424944⟩, ⟨false, 16379795954424944⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G2B3.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B3_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B3.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1892168150282274921⟩, ⟨false, 1892168150282274921⟩⟩ ⟨⟨false, 16379795954424944⟩, ⟨false, 16379795954424944⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G2B3.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B3_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B3.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1892168150282274921⟩, ⟨false, 1892168150282274921⟩⟩ ⟨⟨false, 16379795954424944⟩, ⟨false, 16379795954424944⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S00G2B3.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B3_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B3.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1892168150282274921⟩, ⟨false, 1892168150282274921⟩⟩ ⟨⟨false, 16379795954424944⟩, ⟨false, 16379795954424944⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S00G2B3.highPanels))) = []))))))))
    supCol3N6To7S00G2B3_fin

private theorem supCol3N6To7S00G2B4_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B4 =
      some (⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩, ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩, ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩, ⟨⟨false, 138317897483033084⟩, ⟨false, 138317897483033084⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B4_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 138317897483033084⟩, ⟨false, 138317897483033084⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G2B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨401, 5120⟩, [(⟨false, 946304258116355⟩, ⟨false, 81606504089937848⟩), (⟨false, 1087643768044212⟩, ⟨false, 80954037868844827⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B4_low1 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 138317897483033084⟩, ⟨false, 138317897483033084⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G2B4.lowPanels =
      [some ⟨⟨401, 5120⟩, ⟨1257, 5120⟩, [(⟨false, 15171683223417360⟩, ⟨false, 88417491326442459⟩), (⟨false, 15447119660696729⟩, ⟨false, 80760780873340782⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B4_low2 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 138317897483033084⟩, ⟨false, 138317897483033084⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S00G2B4.lowPanels =
      [some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 9140704950874525⟩, ⟨false, 10790196083917106⟩), (⟨false, 7333739881132771⟩, ⟨false, 7720426435821859⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B4_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G2B4.highPanels =
      [some ⟨⟨7, 20⟩, ⟨221, 400⟩, [⟨false, 1938890622338947⟩, ⟨false, 970963388835655⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B4_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G2B4.highPanels =
      [some ⟨⟨221, 400⟩, ⟨729, 1024⟩, [⟨false, 1287470513057141⟩, ⟨false, 701250421836974⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B4_high2 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S00G2B4.highPanels =
      [some ⟨⟨729, 1024⟩, ⟨14051, 14336⟩, [⟨false, 15502895840675338⟩, ⟨false, 13422931645088776⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B4_high3 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supCol3N6To7S00G2B4.highPanels =
      [some ⟨⟨14051, 14336⟩, ⟨1023, 1024⟩, [⟨false, 219225285008242⟩, ⟨false, 217909280996526⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B4_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨401, 5120⟩, [(⟨false, 946304258116355⟩, ⟨false, 81606504089937848⟩), (⟨false, 1087643768044212⟩, ⟨false, 80954037868844827⟩)]⟩,
      some ⟨⟨401, 5120⟩, ⟨1257, 5120⟩, [(⟨false, 15171683223417360⟩, ⟨false, 88417491326442459⟩), (⟨false, 15447119660696729⟩, ⟨false, 80760780873340782⟩)]⟩,
      some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 9140704950874525⟩, ⟨false, 10790196083917106⟩), (⟨false, 7333739881132771⟩, ⟨false, 7720426435821859⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨221, 400⟩, [⟨false, 1938890622338947⟩, ⟨false, 970963388835655⟩]⟩,
      some ⟨⟨221, 400⟩, ⟨729, 1024⟩, [⟨false, 1287470513057141⟩, ⟨false, 701250421836974⟩]⟩,
      some ⟨⟨729, 1024⟩, ⟨14051, 14336⟩, [⟨false, 15502895840675338⟩, ⟨false, 13422931645088776⟩]⟩,
      some ⟨⟨14051, 14336⟩, ⟨1023, 1024⟩, [⟨false, 219225285008242⟩, ⟨false, 217909280996526⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G2B4_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G2B4_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 138317897483033084⟩, ⟨false, 138317897483033084⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G2B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B4_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 138317897483033084⟩, ⟨false, 138317897483033084⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G2B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B4_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 138317897483033084⟩, ⟨false, 138317897483033084⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S00G2B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 138317897483033084⟩, ⟨false, 138317897483033084⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S00G2B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G2B4.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B4_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G2B4.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B4_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S00G2B4.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B4_high2 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (supCol3N6To7S00G2B4.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B4_high3 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B4.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1842755977232904692⟩, ⟨false, 1842755977232904692⟩⟩ ⟨⟨false, 16594226656090451⟩, ⟨false, 16594226656090451⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 (supCol3N6To7S00G2B4.highPanels))) = []))))))))))
    supCol3N6To7S00G2B4_fin

private theorem supCol3N6To7S00G2B5_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B5 =
      some (⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩, ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩, ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩, ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B5_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G2B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1497, 20480⟩, [(⟨false, 777010748920616⟩, ⟨false, 76760398111961205⟩), (⟨false, 894761429591884⟩, ⟨false, 76221300483480398⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B5_low1 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G2B5.lowPanels =
      [some ⟨⟨1497, 20480⟩, ⟨813, 4096⟩, [(⟨false, 9894949785074331⟩, ⟨false, 80368452063493813⟩), (⟨false, 10493964267469573⟩, ⟨false, 74936289747335449⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B5_low2 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S00G2B5.lowPanels =
      [some ⟨⟨813, 4096⟩, ⟨5777, 20480⟩, [(⟨false, 9360196355662904⟩, ⟨false, 18694907689737952⟩), (⟨false, 8523409554769153⟩, ⟨false, 14920509237426821⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B5_low3 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supCol3N6To7S00G2B5.lowPanels =
      [some ⟨⟨5777, 20480⟩, ⟨7, 20⟩, [(⟨false, 5253766563008402⟩, ⟨false, 4986102116602178⟩), (⟨false, 3973693425773765⟩, ⟨false, 3352669042722156⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B5_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G2B5.highPanels =
      [some ⟨⟨7, 20⟩, ⟨733, 1400⟩, [⟨false, 1845703708714793⟩, ⟨false, 930570701273247⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B5_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G2B5.highPanels =
      [some ⟨⟨733, 1400⟩, ⟨21, 32⟩, [⟨false, 539445286500264⟩, ⟨false, 245840053718667⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B5_high2 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S00G2B5.highPanels =
      [some ⟨⟨21, 32⟩, ⟨25663, 28672⟩, [⟨false, 11572424257850730⟩, ⟨false, 9341573468771845⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B5_high3 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supCol3N6To7S00G2B5.highPanels =
      [some ⟨⟨25663, 28672⟩, ⟨1023, 1024⟩, [⟨false, 4971976193872396⟩, ⟨false, 4777229445154246⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B5_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1497, 20480⟩, [(⟨false, 777010748920616⟩, ⟨false, 76760398111961205⟩), (⟨false, 894761429591884⟩, ⟨false, 76221300483480398⟩)]⟩,
      some ⟨⟨1497, 20480⟩, ⟨813, 4096⟩, [(⟨false, 9894949785074331⟩, ⟨false, 80368452063493813⟩), (⟨false, 10493964267469573⟩, ⟨false, 74936289747335449⟩)]⟩,
      some ⟨⟨813, 4096⟩, ⟨5777, 20480⟩, [(⟨false, 9360196355662904⟩, ⟨false, 18694907689737952⟩), (⟨false, 8523409554769153⟩, ⟨false, 14920509237426821⟩)]⟩,
      some ⟨⟨5777, 20480⟩, ⟨7, 20⟩, [(⟨false, 5253766563008402⟩, ⟨false, 4986102116602178⟩), (⟨false, 3973693425773765⟩, ⟨false, 3352669042722156⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨733, 1400⟩, [⟨false, 1845703708714793⟩, ⟨false, 930570701273247⟩]⟩,
      some ⟨⟨733, 1400⟩, ⟨21, 32⟩, [⟨false, 539445286500264⟩, ⟨false, 245840053718667⟩]⟩,
      some ⟨⟨21, 32⟩, ⟨25663, 28672⟩, [⟨false, 11572424257850730⟩, ⟨false, 9341573468771845⟩]⟩,
      some ⟨⟨25663, 28672⟩, ⟨1023, 1024⟩, [⟨false, 4971976193872396⟩, ⟨false, 4777229445154246⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G2B5_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G2B5_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G2B5.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B5_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G2B5.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B5_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S00G2B5.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B5_low2 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (supCol3N6To7S00G2B5.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B5_low3 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 (supCol3N6To7S00G2B5.lowPanels))) = []))))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G2B5.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B5_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G2B5.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B5_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S00G2B5.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B5_high2 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (supCol3N6To7S00G2B5.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B5_high3 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B5.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1834488859836180496⟩, ⟨false, 1834488859836180496⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 (supCol3N6To7S00G2B5.highPanels))) = []))))))))))
    supCol3N6To7S00G2B5_fin

private theorem supCol3N6To7S00G2B6_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B6 =
      some (⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩, ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩, ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩, ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B6_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G2B6.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1497, 20480⟩, [(⟨false, 777010748915816⟩, ⟨false, 76760398111961205⟩), (⟨false, 894761429586288⟩, ⟨false, 76221300483480398⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B6_low1 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G2B6.lowPanels =
      [some ⟨⟨1497, 20480⟩, ⟨1043, 5120⟩, [(⟨false, 10500791114869165⟩, ⟨false, 82175172548820250⟩), (⟨false, 11089585343846463⟩, ⟨false, 76464940979972915⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B6_low2 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S00G2B6.lowPanels =
      [some ⟨⟨1043, 5120⟩, ⟨1471, 5120⟩, [(⟨false, 9257746709226524⟩, ⟨false, 17494121624899725⟩), (⟨false, 8339290135480093⟩, ⟨false, 13825351821329473⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B6_low3 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supCol3N6To7S00G2B6.lowPanels =
      [some ⟨⟨1471, 5120⟩, ⟨7, 20⟩, [(⟨false, 4751369179304616⟩, ⟨false, 4380492607557419⟩), (⟨false, 3563365832393478⟩, ⟨false, 2919400768214271⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B6_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G2B6.highPanels =
      [some ⟨⟨7, 20⟩, ⟨1493, 2800⟩, [⟨false, 1875698205431407⟩, ⟨false, 942862296915021⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B6_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G2B6.highPanels =
      [some ⟨⟨1493, 2800⟩, ⟨691, 1024⟩, [⟨false, 703470247011565⟩, ⟨false, 338993644114522⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B6_high2 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S00G2B6.highPanels =
      [some ⟨⟨691, 1024⟩, ⟨12967, 14336⟩, [⟨false, 12104848980809445⟩, ⟨false, 9914561077593041⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B6_high3 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supCol3N6To7S00G2B6.highPanels =
      [some ⟨⟨12967, 14336⟩, ⟨1023, 1024⟩, [⟨false, 4244792295468541⟩, ⟨false, 4098329363385830⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G2B6_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B6 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1497, 20480⟩, [(⟨false, 777010748915816⟩, ⟨false, 76760398111961205⟩), (⟨false, 894761429586288⟩, ⟨false, 76221300483480398⟩)]⟩,
      some ⟨⟨1497, 20480⟩, ⟨1043, 5120⟩, [(⟨false, 10500791114869165⟩, ⟨false, 82175172548820250⟩), (⟨false, 11089585343846463⟩, ⟨false, 76464940979972915⟩)]⟩,
      some ⟨⟨1043, 5120⟩, ⟨1471, 5120⟩, [(⟨false, 9257746709226524⟩, ⟨false, 17494121624899725⟩), (⟨false, 8339290135480093⟩, ⟨false, 13825351821329473⟩)]⟩,
      some ⟨⟨1471, 5120⟩, ⟨7, 20⟩, [(⟨false, 4751369179304616⟩, ⟨false, 4380492607557419⟩), (⟨false, 3563365832393478⟩, ⟨false, 2919400768214271⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨1493, 2800⟩, [⟨false, 1875698205431407⟩, ⟨false, 942862296915021⟩]⟩,
      some ⟨⟨1493, 2800⟩, ⟨691, 1024⟩, [⟨false, 703470247011565⟩, ⟨false, 338993644114522⟩]⟩,
      some ⟨⟨691, 1024⟩, ⟨12967, 14336⟩, [⟨false, 12104848980809445⟩, ⟨false, 9914561077593041⟩]⟩,
      some ⟨⟨12967, 14336⟩, ⟨1023, 1024⟩, [⟨false, 4244792295468541⟩, ⟨false, 4098329363385830⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G2B6_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨752963, 800000⟩ ⟨304321, 320000⟩ supCol3N6To7S00G2B6 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G2B6_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G2B6.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B6_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G2B6.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B6_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S00G2B6.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B6_low2 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (supCol3N6To7S00G2B6.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G2B6_low3 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 138641607966120332⟩, ⟨false, 138641607966120332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 (supCol3N6To7S00G2B6.lowPanels))) = []))))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G2B6.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B6_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G2B6.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B6_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S00G2B6.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B6_high2 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (supCol3N6To7S00G2B6.highPanels)) (congrArg₂ List.append supCol3N6To7S00G2B6_high3 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G2B6.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 1832897132431602764⟩, ⟨false, 1832897132431602764⟩⟩ ⟨⟨false, 16671989708428627⟩, ⟨false, 16671989708428627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 (supCol3N6To7S00G2B6.highPanels))) = []))))))))))
    supCol3N6To7S00G2B6_fin

private theorem supCol3N6To7S00G2_ok :
    checkSupportHGroupSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ supCol3N6To7S00G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S00G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S00G2B0, supCol3N6To7S00G2B1, supCol3N6To7S00G2B2, supCol3N6To7S00G2B3, supCol3N6To7S00G2B4, supCol3N6To7S00G2B5, supCol3N6To7S00G2B6] at hsc
  cases hsc with
  | head => exact supCol3N6To7S00G2B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N6To7S00G2B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N6To7S00G2B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N6To7S00G2B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N6To7S00G2B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N6To7S00G2B5_ok
            | tail _ hsc =>
              cases hsc with
              | head => exact supCol3N6To7S00G2B6_ok
              | tail _ hsc =>
                nomatch hsc

private theorem supCol3N6To7S00G3_head :
    checkSupportHGroupHeader ⟨759, 640⟩ supCol3N6To7S00G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G3B0_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨304321, 320000⟩ ⟨384321, 400000⟩ supCol3N6To7S00G3B0 =
      some (⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩, ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩, ⟨⟨false, 16078156839114589⟩, ⟨false, 16078156839114589⟩⟩, ⟨⟨false, 136150111179744760⟩, ⟨false, 136150111179744760⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G3B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G3B0.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 16078156839114589⟩, ⟨false, 16078156839114589⟩⟩ ⟨⟨false, 136150111179744760⟩, ⟨false, 136150111179744760⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4687963961228925⟩, ⟨false, 129630625202727502⟩), (⟨false, 5218844851799868⟩, ⟨false, 126681906639906031⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G3B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G3B0.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 16078156839114589⟩, ⟨false, 16078156839114589⟩⟩ ⟨⟨false, 136150111179744760⟩, ⟨false, 136150111179744760⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G3B0.lowPanels =
      [some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 17371115251653473⟩, ⟨false, 48796832784040529⟩), (⟨false, 16258922995697907⟩, ⟨false, 41221646198274441⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G3B0_low2 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G3B0.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 16078156839114589⟩, ⟨false, 16078156839114589⟩⟩ ⟨⟨false, 136150111179744760⟩, ⟨false, 136150111179744760⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S00G3B0.lowPanels =
      [some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 2979194618386445⟩, ⟨false, 2396429892951116⟩), (⟨false, 2181777442479185⟩, ⟨false, 1542493003319445⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G3B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G3B0.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 16078156839114589⟩, ⟨false, 16078156839114589⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G3B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨1709, 2800⟩, [⟨false, 2175182326962649⟩, ⟨false, 1087114615158899⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G3B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G3B0.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 16078156839114589⟩, ⟨false, 16078156839114589⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G3B0.highPanels =
      [some ⟨⟨1709, 2800⟩, ⟨1023, 1024⟩, [⟨false, 16984347209524697⟩, ⟨false, 14426419032123556⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G3B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨304321, 320000⟩ ⟨384321, 400000⟩ supCol3N6To7S00G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4687963961228925⟩, ⟨false, 129630625202727502⟩), (⟨false, 5218844851799868⟩, ⟨false, 126681906639906031⟩)]⟩,
      some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 17371115251653473⟩, ⟨false, 48796832784040529⟩), (⟨false, 16258922995697907⟩, ⟨false, 41221646198274441⟩)]⟩,
      some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 2979194618386445⟩, ⟨false, 2396429892951116⟩), (⟨false, 2181777442479185⟩, ⟨false, 1542493003319445⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨1709, 2800⟩, [⟨false, 2175182326962649⟩, ⟨false, 1087114615158899⟩]⟩,
      some ⟨⟨1709, 2800⟩, ⟨1023, 1024⟩, [⟨false, 16984347209524697⟩, ⟨false, 14426419032123556⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G3B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨304321, 320000⟩ ⟨384321, 400000⟩ supCol3N6To7S00G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G3B0_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G3B0.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 16078156839114589⟩, ⟨false, 16078156839114589⟩⟩ ⟨⟨false, 136150111179744760⟩, ⟨false, 136150111179744760⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G3B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G3B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G3B0.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 16078156839114589⟩, ⟨false, 16078156839114589⟩⟩ ⟨⟨false, 136150111179744760⟩, ⟨false, 136150111179744760⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G3B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G3B0_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G3B0.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 16078156839114589⟩, ⟨false, 16078156839114589⟩⟩ ⟨⟨false, 136150111179744760⟩, ⟨false, 136150111179744760⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S00G3B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G3B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G3B0.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 16078156839114589⟩, ⟨false, 16078156839114589⟩⟩ ⟨⟨false, 136150111179744760⟩, ⟨false, 136150111179744760⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S00G3B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G3B0.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 16078156839114589⟩, ⟨false, 16078156839114589⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G3B0.highPanels)) (congrArg₂ List.append supCol3N6To7S00G3B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G3B0.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 16078156839114589⟩, ⟨false, 16078156839114589⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G3B0.highPanels)) (congrArg₂ List.append supCol3N6To7S00G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G3B0.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 16078156839114589⟩, ⟨false, 16078156839114589⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G3B0.highPanels))) = []))))))
    supCol3N6To7S00G3B0_fin

private theorem supCol3N6To7S00G3_ok :
    checkSupportHGroupSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ supCol3N6To7S00G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S00G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S00G3B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S00G3B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N6To7S00G4_head :
    checkSupportHGroupHeader ⟨759, 640⟩ supCol3N6To7S00G4 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G4B0_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩ ⟨false, 2451647674627342643⟩
      ⟨384321, 400000⟩ ⟨1, 1⟩ supCol3N6To7S00G4B0 =
      some (⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩, ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩, ⟨⟨false, 15478173277663641⟩, ⟨false, 15478173277663641⟩⟩, ⟨⟨false, 133585623567244156⟩, ⟨false, 133585623567244156⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G4B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G4B0.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 15478173277663641⟩, ⟨false, 15478173277663641⟩⟩ ⟨⟨false, 133585623567244156⟩, ⟨false, 133585623567244156⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G4B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨115, 512⟩, [(⟨false, 13448681879938305⟩, ⟨false, 165220422505419699⟩), (⟨false, 14080269900990512⟩, ⟨false, 157903375387006310⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G4B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G4B0.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 15478173277663641⟩, ⟨false, 15478173277663641⟩⟩ ⟨⟨false, 133585623567244156⟩, ⟨false, 133585623567244156⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G4B0.lowPanels =
      [some ⟨⟨115, 512⟩, ⟨7, 20⟩, [(⟨false, 11485500104106802⟩, ⟨false, 15642994260468940⟩), (⟨false, 9550404670206841⟩, ⟨false, 11588620097022586⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G4B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G4B0.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 15478173277663641⟩, ⟨false, 15478173277663641⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S00G4B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨167, 256⟩, [⟨false, 2501186983751245⟩, ⟨false, 1268632295195071⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G4B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G4B0.c
      ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 15478173277663641⟩, ⟨false, 15478173277663641⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S00G4B0.highPanels =
      [some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 16723073754396759⟩, ⟨false, 14291066305910701⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S00G4B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨384321, 400000⟩ ⟨1, 1⟩ supCol3N6To7S00G4B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨115, 512⟩, [(⟨false, 13448681879938305⟩, ⟨false, 165220422505419699⟩), (⟨false, 14080269900990512⟩, ⟨false, 157903375387006310⟩)]⟩,
      some ⟨⟨115, 512⟩, ⟨7, 20⟩, [(⟨false, 11485500104106802⟩, ⟨false, 15642994260468940⟩), (⟨false, 9550404670206841⟩, ⟨false, 11588620097022586⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨167, 256⟩, [⟨false, 2501186983751245⟩, ⟨false, 1268632295195071⟩]⟩,
      some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 16723073754396759⟩, ⟨false, 14291066305910701⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S00G4B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ ⟨384321, 400000⟩ ⟨1, 1⟩ supCol3N6To7S00G4B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S00G4B0_bds supCol3N6To7Sl00_a0_eq supCol3N6To7Sl00_endN_eq supCol3N6To7Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G4B0.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 15478173277663641⟩, ⟨false, 15478173277663641⟩⟩ ⟨⟨false, 133585623567244156⟩, ⟨false, 133585623567244156⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G4B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G4B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G4B0.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 15478173277663641⟩, ⟨false, 15478173277663641⟩⟩ ⟨⟨false, 133585623567244156⟩, ⟨false, 133585623567244156⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G4B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S00G4B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G4B0.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 15478173277663641⟩, ⟨false, 15478173277663641⟩⟩ ⟨⟨false, 133585623567244156⟩, ⟨false, 133585623567244156⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G4B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G4B0.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 15478173277663641⟩, ⟨false, 15478173277663641⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S00G4B0.highPanels)) (congrArg₂ List.append supCol3N6To7S00G4B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G4B0.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 15478173277663641⟩, ⟨false, 15478173277663641⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S00G4B0.highPanels)) (congrArg₂ List.append supCol3N6To7S00G4B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ supCol3N6To7S00G4B0.c ⟨⟨false, 2451647674627342643⟩, ⟨false, 2451647674627342643⟩⟩ ⟨⟨false, 2049132019357282303⟩, ⟨false, 2049132019357282303⟩⟩ ⟨⟨false, 15478173277663641⟩, ⟨false, 15478173277663641⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S00G4B0.highPanels))) = []))))))
    supCol3N6To7S00G4B0_fin

private theorem supCol3N6To7S00G4_ok :
    checkSupportHGroupSpec [6, 7] ⟨237, 200⟩ ⟨759, 640⟩ ⟨13, 5⟩ ⟨940527887, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2451647674627342643⟩ supCol3N6To7S00G4 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S00G4_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S00G4B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S00G4B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip00_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip00 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip00_head supCol3N6To7Strip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S00G0, supCol3N6To7S00G1, supCol3N6To7S00G2, supCol3N6To7S00G3, supCol3N6To7S00G4] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S00G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N6To7S00G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N6To7S00G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N6To7S00G3_ok
        | tail _ hgrp =>
          cases hgrp with
          | head => exact supCol3N6To7S00G4_ok
          | tail _ hgrp =>
            nomatch hgrp

end BerryEsseen
