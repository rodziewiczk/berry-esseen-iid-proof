module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 12)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl12_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl12_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl12_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip12_dbase :
    computeStripDBaseHi supCol3N5Strip12.rhoLo supCol3N5Strip12.rhoHi supCol3N5Strip12.R
      supCol3N5Strip12.bRhoHiHi supCol3N5Strip12.bRhoLoHi supCol3N5Strip12.sRhoLo = some ⟨false, 2471681601925427266⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip12_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip12 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G0_head :
    checkSupportHGroupHeader ⟨155, 128⟩ supCol3N5S12G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G0B0_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨4129, 5000⟩ ⟨9129, 10000⟩ supCol3N5S12G0B0 =
      some (⟨⟨false, 2448617926040444365⟩, ⟨false, 2448617926040444365⟩⟩, ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩, ⟨⟨false, 16211325646830372⟩, ⟨false, 16211325646830372⟩⟩, ⟨⟨false, 136712786367681203⟩, ⟨false, 136712786367681203⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G0B0.c
      ⟨⟨false, 2448617926040444365⟩, ⟨false, 2448617926040444365⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 16211325646830372⟩, ⟨false, 16211325646830372⟩⟩ ⟨⟨false, 136712786367681203⟩, ⟨false, 136712786367681203⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29970896176636395⟩, ⟨false, 191455487039586964⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G0B0.c
      ⟨⟨false, 2448617926040444365⟩, ⟨false, 2448617926040444365⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 16211325646830372⟩, ⟨false, 16211325646830372⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 8156089655975132⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G0B0.c
      ⟨⟨false, 2448617926040444365⟩, ⟨false, 2448617926040444365⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 16211325646830372⟩, ⟨false, 16211325646830372⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G0B0.highPanels =
      [some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 21272256288559024⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨4129, 5000⟩ ⟨9129, 10000⟩ supCol3N5S12G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29970896176636395⟩, ⟨false, 191455487039586964⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 8156089655975132⟩]⟩,
      some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 21272256288559024⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G0B0_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨4129, 5000⟩ ⟨9129, 10000⟩ supCol3N5S12G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G0B0_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G0B0.c ⟨⟨false, 2448617926040444365⟩, ⟨false, 2448617926040444365⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 16211325646830372⟩, ⟨false, 16211325646830372⟩⟩ ⟨⟨false, 136712786367681203⟩, ⟨false, 136712786367681203⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S12G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G0B0.c ⟨⟨false, 2448617926040444365⟩, ⟨false, 2448617926040444365⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 16211325646830372⟩, ⟨false, 16211325646830372⟩⟩ ⟨⟨false, 136712786367681203⟩, ⟨false, 136712786367681203⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S12G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G0B0.c ⟨⟨false, 2448617926040444365⟩, ⟨false, 2448617926040444365⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 16211325646830372⟩, ⟨false, 16211325646830372⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G0B0.highPanels)) (congrArg₂ List.append supCol3N5S12G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G0B0.c ⟨⟨false, 2448617926040444365⟩, ⟨false, 2448617926040444365⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 16211325646830372⟩, ⟨false, 16211325646830372⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G0B0.highPanels)) (congrArg₂ List.append supCol3N5S12G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G0B0.c ⟨⟨false, 2448617926040444365⟩, ⟨false, 2448617926040444365⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 16211325646830372⟩, ⟨false, 16211325646830372⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G0B0.highPanels))) = []))))))
    supCol3N5S12G0B0_fin

private theorem supCol3N5S12G0_ok :
    checkSupportHGroupSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ supCol3N5S12G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S12G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S12G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S12G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S12G1_head :
    checkSupportHGroupHeader ⟨155, 128⟩ supCol3N5S12G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G1B0_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨9129, 10000⟩ ⟨73903, 80000⟩ supCol3N5S12G1B0 =
      some (⟨⟨false, 2461170358921851411⟩, ⟨false, 2461170358921851411⟩⟩, ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩, ⟨⟨false, 17810531431954249⟩, ⟨false, 17810531431954249⟩⟩, ⟨⟨false, 143297399475273918⟩, ⟨false, 143297399475273918⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G1B0.c
      ⟨⟨false, 2461170358921851411⟩, ⟨false, 2461170358921851411⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17810531431954249⟩, ⟨false, 17810531431954249⟩⟩ ⟨⟨false, 143297399475273918⟩, ⟨false, 143297399475273918⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17514977505209805⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G1B0_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G1B0.c
      ⟨⟨false, 2461170358921851411⟩, ⟨false, 2461170358921851411⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17810531431954249⟩, ⟨false, 17810531431954249⟩⟩ ⟨⟨false, 143297399475273918⟩, ⟨false, 143297399475273918⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G1B0.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11592874988811663⟩, ⟨false, 13180999758500999⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G1B0.c
      ⟨⟨false, 2461170358921851411⟩, ⟨false, 2461170358921851411⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17810531431954249⟩, ⟨false, 17810531431954249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G1B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 8540365410945306⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G1B0.c
      ⟨⟨false, 2461170358921851411⟩, ⟨false, 2461170358921851411⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17810531431954249⟩, ⟨false, 17810531431954249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G1B0.highPanels =
      [some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 20815107778494001⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨9129, 10000⟩ ⟨73903, 80000⟩ supCol3N5S12G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17514977505209805⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11592874988811663⟩, ⟨false, 13180999758500999⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 8540365410945306⟩]⟩,
      some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 20815107778494001⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G1B0_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨9129, 10000⟩ ⟨73903, 80000⟩ supCol3N5S12G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G1B0_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G1B0.c ⟨⟨false, 2461170358921851411⟩, ⟨false, 2461170358921851411⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17810531431954249⟩, ⟨false, 17810531431954249⟩⟩ ⟨⟨false, 143297399475273918⟩, ⟨false, 143297399475273918⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S12G1B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G1B0.c ⟨⟨false, 2461170358921851411⟩, ⟨false, 2461170358921851411⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17810531431954249⟩, ⟨false, 17810531431954249⟩⟩ ⟨⟨false, 143297399475273918⟩, ⟨false, 143297399475273918⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S12G1B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G1B0.c ⟨⟨false, 2461170358921851411⟩, ⟨false, 2461170358921851411⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17810531431954249⟩, ⟨false, 17810531431954249⟩⟩ ⟨⟨false, 143297399475273918⟩, ⟨false, 143297399475273918⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G1B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G1B0.c ⟨⟨false, 2461170358921851411⟩, ⟨false, 2461170358921851411⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17810531431954249⟩, ⟨false, 17810531431954249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G1B0.highPanels)) (congrArg₂ List.append supCol3N5S12G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G1B0.c ⟨⟨false, 2461170358921851411⟩, ⟨false, 2461170358921851411⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17810531431954249⟩, ⟨false, 17810531431954249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G1B0.highPanels)) (congrArg₂ List.append supCol3N5S12G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G1B0.c ⟨⟨false, 2461170358921851411⟩, ⟨false, 2461170358921851411⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17810531431954249⟩, ⟨false, 17810531431954249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G1B0.highPanels))) = []))))))
    supCol3N5S12G1B0_fin

private theorem supCol3N5S12G1_ok :
    checkSupportHGroupSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ supCol3N5S12G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S12G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S12G1B0] at hsc
  cases hsc with
  | head => exact supCol3N5S12G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S12G2_head :
    checkSupportHGroupHeader ⟨155, 128⟩ supCol3N5S12G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G2B0_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨73903, 80000⟩ ⟨148677, 160000⟩ supCol3N5S12G2B0 =
      some (⟨⟨false, 2467446575362554935⟩, ⟨false, 2467446575362554935⟩⟩, ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩, ⟨⟨false, 18580441468007482⟩, ⟨false, 18580441468007482⟩⟩, ⟨⟨false, 146361847943904558⟩, ⟨false, 146361847943904558⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G2B0.c
      ⟨⟨false, 2467446575362554935⟩, ⟨false, 2467446575362554935⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18580441468007482⟩, ⟨false, 18580441468007482⟩⟩ ⟨⟨false, 146361847943904558⟩, ⟨false, 146361847943904558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17865401166211537⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G2B0_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G2B0.c
      ⟨⟨false, 2467446575362554935⟩, ⟨false, 2467446575362554935⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18580441468007482⟩, ⟨false, 18580441468007482⟩⟩ ⟨⟨false, 146361847943904558⟩, ⟨false, 146361847943904558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G2B0.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11565902290347107⟩, ⟨false, 13179532345762739⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G2B0.c
      ⟨⟨false, 2467446575362554935⟩, ⟨false, 2467446575362554935⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18580441468007482⟩, ⟨false, 18580441468007482⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G2B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨23, 32⟩, [⟨false, 7649802691616679⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G2B0.c
      ⟨⟨false, 2467446575362554935⟩, ⟨false, 2467446575362554935⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18580441468007482⟩, ⟨false, 18580441468007482⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G2B0.highPanels =
      [some ⟨⟨23, 32⟩, ⟨1023, 1024⟩, [⟨false, 21320274717692191⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨73903, 80000⟩ ⟨148677, 160000⟩ supCol3N5S12G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17865401166211537⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11565902290347107⟩, ⟨false, 13179532345762739⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨23, 32⟩, [⟨false, 7649802691616679⟩]⟩,
      some ⟨⟨23, 32⟩, ⟨1023, 1024⟩, [⟨false, 21320274717692191⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G2B0_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨73903, 80000⟩ ⟨148677, 160000⟩ supCol3N5S12G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G2B0_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G2B0.c ⟨⟨false, 2467446575362554935⟩, ⟨false, 2467446575362554935⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18580441468007482⟩, ⟨false, 18580441468007482⟩⟩ ⟨⟨false, 146361847943904558⟩, ⟨false, 146361847943904558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S12G2B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G2B0.c ⟨⟨false, 2467446575362554935⟩, ⟨false, 2467446575362554935⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18580441468007482⟩, ⟨false, 18580441468007482⟩⟩ ⟨⟨false, 146361847943904558⟩, ⟨false, 146361847943904558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S12G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G2B0.c ⟨⟨false, 2467446575362554935⟩, ⟨false, 2467446575362554935⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18580441468007482⟩, ⟨false, 18580441468007482⟩⟩ ⟨⟨false, 146361847943904558⟩, ⟨false, 146361847943904558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G2B0.c ⟨⟨false, 2467446575362554935⟩, ⟨false, 2467446575362554935⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18580441468007482⟩, ⟨false, 18580441468007482⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G2B0.highPanels)) (congrArg₂ List.append supCol3N5S12G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G2B0.c ⟨⟨false, 2467446575362554935⟩, ⟨false, 2467446575362554935⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18580441468007482⟩, ⟨false, 18580441468007482⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G2B0.highPanels)) (congrArg₂ List.append supCol3N5S12G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G2B0.c ⟨⟨false, 2467446575362554935⟩, ⟨false, 2467446575362554935⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18580441468007482⟩, ⟨false, 18580441468007482⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G2B0.highPanels))) = []))))))
    supCol3N5S12G2B0_fin

private theorem supCol3N5S12G2_ok :
    checkSupportHGroupSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ supCol3N5S12G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S12G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S12G2B0] at hsc
  cases hsc with
  | head => exact supCol3N5S12G2B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S12G3_head :
    checkSupportHGroupHeader ⟨155, 128⟩ supCol3N5S12G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G3B0_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨148677, 160000⟩ ⟨11929, 12800⟩ supCol3N5S12G3B0 =
      some (⟨⟨false, 2470584683582906696⟩, ⟨false, 2470584683582906696⟩⟩, ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩, ⟨⟨false, 18958204737134155⟩, ⟨false, 18958204737134155⟩⟩, ⟨⟨false, 147842219714739686⟩, ⟨false, 147842219714739686⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G3B0_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G3B0.c
      ⟨⟨false, 2470584683582906696⟩, ⟨false, 2470584683582906696⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18958204737134155⟩, ⟨false, 18958204737134155⟩⟩ ⟨⟨false, 147842219714739686⟩, ⟨false, 147842219714739686⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1901, 12800⟩, [(⟨false, 4970246194530761⟩, ⟨false, 137882283849065344⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G3B0_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G3B0.c
      ⟨⟨false, 2470584683582906696⟩, ⟨false, 2470584683582906696⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18958204737134155⟩, ⟨false, 18958204737134155⟩⟩ ⟨⟨false, 147842219714739686⟩, ⟨false, 147842219714739686⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G3B0.lowPanels =
      [some ⟨⟨1901, 12800⟩, ⟨4169, 12800⟩, [(⟨false, 20576383071702350⟩, ⟨false, 56021176073097879⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G3B0_low2 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G3B0.c
      ⟨⟨false, 2470584683582906696⟩, ⟨false, 2470584683582906696⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18958204737134155⟩, ⟨false, 18958204737134155⟩⟩ ⟨⟨false, 147842219714739686⟩, ⟨false, 147842219714739686⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G3B0.lowPanels =
      [some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 3850136145993836⟩, ⟨false, 3118576909102317⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G3B0_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G3B0.c
      ⟨⟨false, 2470584683582906696⟩, ⟨false, 2470584683582906696⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18958204737134155⟩, ⟨false, 18958204737134155⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G3B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨719, 1200⟩, [⟨false, 3791405990511927⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G3B0_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G3B0.c
      ⟨⟨false, 2470584683582906696⟩, ⟨false, 2470584683582906696⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18958204737134155⟩, ⟨false, 18958204737134155⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G3B0.highPanels =
      [some ⟨⟨719, 1200⟩, ⟨6101, 7168⟩, [⟨false, 11725771114142893⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G3B0_high2 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G3B0.c
      ⟨⟨false, 2470584683582906696⟩, ⟨false, 2470584683582906696⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18958204737134155⟩, ⟨false, 18958204737134155⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G3B0.highPanels =
      [some ⟨⟨6101, 7168⟩, ⟨1023, 1024⟩, [⟨false, 9094930933734114⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G3B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨148677, 160000⟩ ⟨11929, 12800⟩ supCol3N5S12G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1901, 12800⟩, [(⟨false, 4970246194530761⟩, ⟨false, 137882283849065344⟩)]⟩,
      some ⟨⟨1901, 12800⟩, ⟨4169, 12800⟩, [(⟨false, 20576383071702350⟩, ⟨false, 56021176073097879⟩)]⟩,
      some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 3850136145993836⟩, ⟨false, 3118576909102317⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨719, 1200⟩, [⟨false, 3791405990511927⟩]⟩,
      some ⟨⟨719, 1200⟩, ⟨6101, 7168⟩, [⟨false, 11725771114142893⟩]⟩,
      some ⟨⟨6101, 7168⟩, ⟨1023, 1024⟩, [⟨false, 9094930933734114⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G3B0_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨148677, 160000⟩ ⟨11929, 12800⟩ supCol3N5S12G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G3B0_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G3B0.c ⟨⟨false, 2470584683582906696⟩, ⟨false, 2470584683582906696⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18958204737134155⟩, ⟨false, 18958204737134155⟩⟩ ⟨⟨false, 147842219714739686⟩, ⟨false, 147842219714739686⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S12G3B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G3B0.c ⟨⟨false, 2470584683582906696⟩, ⟨false, 2470584683582906696⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18958204737134155⟩, ⟨false, 18958204737134155⟩⟩ ⟨⟨false, 147842219714739686⟩, ⟨false, 147842219714739686⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S12G3B0_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G3B0.c ⟨⟨false, 2470584683582906696⟩, ⟨false, 2470584683582906696⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18958204737134155⟩, ⟨false, 18958204737134155⟩⟩ ⟨⟨false, 147842219714739686⟩, ⟨false, 147842219714739686⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S12G3B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G3B0.c ⟨⟨false, 2470584683582906696⟩, ⟨false, 2470584683582906696⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18958204737134155⟩, ⟨false, 18958204737134155⟩⟩ ⟨⟨false, 147842219714739686⟩, ⟨false, 147842219714739686⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G3B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G3B0.c ⟨⟨false, 2470584683582906696⟩, ⟨false, 2470584683582906696⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18958204737134155⟩, ⟨false, 18958204737134155⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G3B0.highPanels)) (congrArg₂ List.append supCol3N5S12G3B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G3B0.c ⟨⟨false, 2470584683582906696⟩, ⟨false, 2470584683582906696⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18958204737134155⟩, ⟨false, 18958204737134155⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G3B0.highPanels)) (congrArg₂ List.append supCol3N5S12G3B0_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G3B0.c ⟨⟨false, 2470584683582906696⟩, ⟨false, 2470584683582906696⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18958204737134155⟩, ⟨false, 18958204737134155⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G3B0.highPanels)) (congrArg₂ List.append supCol3N5S12G3B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G3B0.c ⟨⟨false, 2470584683582906696⟩, ⟨false, 2470584683582906696⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18958204737134155⟩, ⟨false, 18958204737134155⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G3B0.highPanels))) = []))))))))
    supCol3N5S12G3B0_fin

private theorem supCol3N5S12G3_ok :
    checkSupportHGroupSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ supCol3N5S12G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S12G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S12G3B0] at hsc
  cases hsc with
  | head => exact supCol3N5S12G3B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S12G4_head :
    checkSupportHGroupHeader ⟨155, 128⟩ supCol3N5S12G4 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G4B0_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B0 =
      some (⟨⟨false, 2430860379401782192⟩, ⟨false, 2430860379401782192⟩⟩, ⟨⟨false, 2163310961294039978⟩, ⟨false, 2163310961294039978⟩⟩, ⟨⟨false, 12550094841852836⟩, ⟨false, 12550094841852836⟩⟩, ⟨⟨false, 120288296305283171⟩, ⟨false, 120288296305283171⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B0_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B0.c
      ⟨⟨false, 2430860379401782192⟩, ⟨false, 2430860379401782192⟩⟩ ⟨⟨false, 2163310961294039978⟩, ⟨false, 2163310961294039978⟩⟩ ⟨⟨false, 12550094841852836⟩, ⟨false, 12550094841852836⟩⟩ ⟨⟨false, 120288296305283171⟩, ⟨false, 120288296305283171⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 30279784925662116⟩, ⟨false, 190354876329869232⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B0_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B0.c
      ⟨⟨false, 2430860379401782192⟩, ⟨false, 2430860379401782192⟩⟩ ⟨⟨false, 2163310961294039978⟩, ⟨false, 2163310961294039978⟩⟩ ⟨⟨false, 12550094841852836⟩, ⟨false, 12550094841852836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨2843, 3584⟩, [⟨false, 13845420462536115⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B0_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B0.c
      ⟨⟨false, 2430860379401782192⟩, ⟨false, 2430860379401782192⟩⟩ ⟨⟨false, 2163310961294039978⟩, ⟨false, 2163310961294039978⟩⟩ ⟨⟨false, 12550094841852836⟩, ⟨false, 12550094841852836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G4B0.highPanels =
      [some ⟨⟨2843, 3584⟩, ⟨1023, 1024⟩, [⟨false, 15872216142667279⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 30279784925662116⟩, ⟨false, 190354876329869232⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨2843, 3584⟩, [⟨false, 13845420462536115⟩]⟩,
      some ⟨⟨2843, 3584⟩, ⟨1023, 1024⟩, [⟨false, 15872216142667279⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G4B0_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G4B0_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B0.c ⟨⟨false, 2430860379401782192⟩, ⟨false, 2430860379401782192⟩⟩ ⟨⟨false, 2163310961294039978⟩, ⟨false, 2163310961294039978⟩⟩ ⟨⟨false, 12550094841852836⟩, ⟨false, 12550094841852836⟩⟩ ⟨⟨false, 120288296305283171⟩, ⟨false, 120288296305283171⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B0.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B0.c ⟨⟨false, 2430860379401782192⟩, ⟨false, 2430860379401782192⟩⟩ ⟨⟨false, 2163310961294039978⟩, ⟨false, 2163310961294039978⟩⟩ ⟨⟨false, 12550094841852836⟩, ⟨false, 12550094841852836⟩⟩ ⟨⟨false, 120288296305283171⟩, ⟨false, 120288296305283171⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S12G4B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B0.c ⟨⟨false, 2430860379401782192⟩, ⟨false, 2430860379401782192⟩⟩ ⟨⟨false, 2163310961294039978⟩, ⟨false, 2163310961294039978⟩⟩ ⟨⟨false, 12550094841852836⟩, ⟨false, 12550094841852836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B0.highPanels)) (congrArg₂ List.append supCol3N5S12G4B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B0.c ⟨⟨false, 2430860379401782192⟩, ⟨false, 2430860379401782192⟩⟩ ⟨⟨false, 2163310961294039978⟩, ⟨false, 2163310961294039978⟩⟩ ⟨⟨false, 12550094841852836⟩, ⟨false, 12550094841852836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G4B0.highPanels)) (congrArg₂ List.append supCol3N5S12G4B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B0.c ⟨⟨false, 2430860379401782192⟩, ⟨false, 2430860379401782192⟩⟩ ⟨⟨false, 2163310961294039978⟩, ⟨false, 2163310961294039978⟩⟩ ⟨⟨false, 12550094841852836⟩, ⟨false, 12550094841852836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G4B0.highPanels))) = []))))))
    supCol3N5S12G4B0_fin

private theorem supCol3N5S12G4B1_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B1 =
      some (⟨⟨false, 2448874948454514908⟩, ⟨false, 2448874948454514908⟩⟩, ⟨⟨false, 2117017768341583889⟩, ⟨false, 2117017768341583889⟩⟩, ⟨⟨false, 15383464294707579⟩, ⟨false, 15383464294707579⟩⟩, ⟨⟨false, 133176299696004357⟩, ⟨false, 133176299696004357⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B1_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B1.c
      ⟨⟨false, 2448874948454514908⟩, ⟨false, 2448874948454514908⟩⟩ ⟨⟨false, 2117017768341583889⟩, ⟨false, 2117017768341583889⟩⟩ ⟨⟨false, 15383464294707579⟩, ⟨false, 15383464294707579⟩⟩ ⟨⟨false, 133176299696004357⟩, ⟨false, 133176299696004357⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 30316083522114801⟩, ⟨false, 191545897813061917⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B1_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B1.c
      ⟨⟨false, 2448874948454514908⟩, ⟨false, 2448874948454514908⟩⟩ ⟨⟨false, 2117017768341583889⟩, ⟨false, 2117017768341583889⟩⟩ ⟨⟨false, 15383464294707579⟩, ⟨false, 15383464294707579⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 7845395655527030⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B1_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B1.c
      ⟨⟨false, 2448874948454514908⟩, ⟨false, 2448874948454514908⟩⟩ ⟨⟨false, 2117017768341583889⟩, ⟨false, 2117017768341583889⟩⟩ ⟨⟨false, 15383464294707579⟩, ⟨false, 15383464294707579⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G4B1.highPanels =
      [some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 21289283797807220⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 30316083522114801⟩, ⟨false, 191545897813061917⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 7845395655527030⟩]⟩,
      some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 21289283797807220⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G4B1_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G4B1_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B1.c ⟨⟨false, 2448874948454514908⟩, ⟨false, 2448874948454514908⟩⟩ ⟨⟨false, 2117017768341583889⟩, ⟨false, 2117017768341583889⟩⟩ ⟨⟨false, 15383464294707579⟩, ⟨false, 15383464294707579⟩⟩ ⟨⟨false, 133176299696004357⟩, ⟨false, 133176299696004357⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B1.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B1_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B1.c ⟨⟨false, 2448874948454514908⟩, ⟨false, 2448874948454514908⟩⟩ ⟨⟨false, 2117017768341583889⟩, ⟨false, 2117017768341583889⟩⟩ ⟨⟨false, 15383464294707579⟩, ⟨false, 15383464294707579⟩⟩ ⟨⟨false, 133176299696004357⟩, ⟨false, 133176299696004357⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S12G4B1.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B1.c ⟨⟨false, 2448874948454514908⟩, ⟨false, 2448874948454514908⟩⟩ ⟨⟨false, 2117017768341583889⟩, ⟨false, 2117017768341583889⟩⟩ ⟨⟨false, 15383464294707579⟩, ⟨false, 15383464294707579⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B1.highPanels)) (congrArg₂ List.append supCol3N5S12G4B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B1.c ⟨⟨false, 2448874948454514908⟩, ⟨false, 2448874948454514908⟩⟩ ⟨⟨false, 2117017768341583889⟩, ⟨false, 2117017768341583889⟩⟩ ⟨⟨false, 15383464294707579⟩, ⟨false, 15383464294707579⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G4B1.highPanels)) (congrArg₂ List.append supCol3N5S12G4B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B1.c ⟨⟨false, 2448874948454514908⟩, ⟨false, 2448874948454514908⟩⟩ ⟨⟨false, 2117017768341583889⟩, ⟨false, 2117017768341583889⟩⟩ ⟨⟨false, 15383464294707579⟩, ⟨false, 15383464294707579⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G4B1.highPanels))) = []))))))
    supCol3N5S12G4B1_fin

private theorem supCol3N5S12G4B2_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B2 =
      some (⟨⟨false, 2460584418338791173⟩, ⟨false, 2460584418338791173⟩⟩, ⟨⟨false, 2031943483195551839⟩, ⟨false, 2031943483195551839⟩⟩, ⟨⟨false, 17159886278542515⟩, ⟨false, 17159886278542515⟩⟩, ⟨⟨false, 140655614559603075⟩, ⟨false, 140655614559603075⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B2_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B2.c
      ⟨⟨false, 2460584418338791173⟩, ⟨false, 2460584418338791173⟩⟩ ⟨⟨false, 2031943483195551839⟩, ⟨false, 2031943483195551839⟩⟩ ⟨⟨false, 17159886278542515⟩, ⟨false, 17159886278542515⟩⟩ ⟨⟨false, 140655614559603075⟩, ⟨false, 140655614559603075⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17213273189459517⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B2_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B2.c
      ⟨⟨false, 2460584418338791173⟩, ⟨false, 2460584418338791173⟩⟩ ⟨⟨false, 2031943483195551839⟩, ⟨false, 2031943483195551839⟩⟩ ⟨⟨false, 17159886278542515⟩, ⟨false, 17159886278542515⟩⟩ ⟨⟨false, 140655614559603075⟩, ⟨false, 140655614559603075⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G4B2.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11758619537322656⟩, ⟨false, 13209909593652260⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B2_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B2.c
      ⟨⟨false, 2460584418338791173⟩, ⟨false, 2460584418338791173⟩⟩ ⟨⟨false, 2031943483195551839⟩, ⟨false, 2031943483195551839⟩⟩ ⟨⟨false, 17159886278542515⟩, ⟨false, 17159886278542515⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 8567439103580145⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B2_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B2.c
      ⟨⟨false, 2460584418338791173⟩, ⟨false, 2460584418338791173⟩⟩ ⟨⟨false, 2031943483195551839⟩, ⟨false, 2031943483195551839⟩⟩ ⟨⟨false, 17159886278542515⟩, ⟨false, 17159886278542515⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G4B2.highPanels =
      [some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 20677461431892073⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17213273189459517⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11758619537322656⟩, ⟨false, 13209909593652260⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 8567439103580145⟩]⟩,
      some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 20677461431892073⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G4B2_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G4B2_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B2.c ⟨⟨false, 2460584418338791173⟩, ⟨false, 2460584418338791173⟩⟩ ⟨⟨false, 2031943483195551839⟩, ⟨false, 2031943483195551839⟩⟩ ⟨⟨false, 17159886278542515⟩, ⟨false, 17159886278542515⟩⟩ ⟨⟨false, 140655614559603075⟩, ⟨false, 140655614559603075⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B2.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B2.c ⟨⟨false, 2460584418338791173⟩, ⟨false, 2460584418338791173⟩⟩ ⟨⟨false, 2031943483195551839⟩, ⟨false, 2031943483195551839⟩⟩ ⟨⟨false, 17159886278542515⟩, ⟨false, 17159886278542515⟩⟩ ⟨⟨false, 140655614559603075⟩, ⟨false, 140655614559603075⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G4B2.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B2.c ⟨⟨false, 2460584418338791173⟩, ⟨false, 2460584418338791173⟩⟩ ⟨⟨false, 2031943483195551839⟩, ⟨false, 2031943483195551839⟩⟩ ⟨⟨false, 17159886278542515⟩, ⟨false, 17159886278542515⟩⟩ ⟨⟨false, 140655614559603075⟩, ⟨false, 140655614559603075⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G4B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B2.c ⟨⟨false, 2460584418338791173⟩, ⟨false, 2460584418338791173⟩⟩ ⟨⟨false, 2031943483195551839⟩, ⟨false, 2031943483195551839⟩⟩ ⟨⟨false, 17159886278542515⟩, ⟨false, 17159886278542515⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B2.highPanels)) (congrArg₂ List.append supCol3N5S12G4B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B2.c ⟨⟨false, 2460584418338791173⟩, ⟨false, 2460584418338791173⟩⟩ ⟨⟨false, 2031943483195551839⟩, ⟨false, 2031943483195551839⟩⟩ ⟨⟨false, 17159886278542515⟩, ⟨false, 17159886278542515⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G4B2.highPanels)) (congrArg₂ List.append supCol3N5S12G4B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B2.c ⟨⟨false, 2460584418338791173⟩, ⟨false, 2460584418338791173⟩⟩ ⟨⟨false, 2031943483195551839⟩, ⟨false, 2031943483195551839⟩⟩ ⟨⟨false, 17159886278542515⟩, ⟨false, 17159886278542515⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G4B2.highPanels))) = []))))))
    supCol3N5S12G4B2_fin

private theorem supCol3N5S12G4B3_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B3 =
      some (⟨⟨false, 2467114699620406783⟩, ⟨false, 2467114699620406783⟩⟩, ⟨⟨false, 1950885750403648288⟩, ⟨false, 1950885750403648288⟩⟩, ⟨⟨false, 18128247065992563⟩, ⟨false, 18128247065992563⟩⟩, ⟨⟨false, 144569865059108377⟩, ⟨false, 144569865059108377⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B3_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B3.c
      ⟨⟨false, 2467114699620406783⟩, ⟨false, 2467114699620406783⟩⟩ ⟨⟨false, 1950885750403648288⟩, ⟨false, 1950885750403648288⟩⟩ ⟨⟨false, 18128247065992563⟩, ⟨false, 18128247065992563⟩⟩ ⟨⟨false, 144569865059108377⟩, ⟨false, 144569865059108377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17660428441482797⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B3_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B3.c
      ⟨⟨false, 2467114699620406783⟩, ⟨false, 2467114699620406783⟩⟩ ⟨⟨false, 1950885750403648288⟩, ⟨false, 1950885750403648288⟩⟩ ⟨⟨false, 18128247065992563⟩, ⟨false, 18128247065992563⟩⟩ ⟨⟨false, 144569865059108377⟩, ⟨false, 144569865059108377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G4B3.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11644221188171527⟩, ⟨false, 13180999758500999⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B3_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B3.c
      ⟨⟨false, 2467114699620406783⟩, ⟨false, 2467114699620406783⟩⟩ ⟨⟨false, 1950885750403648288⟩, ⟨false, 1950885750403648288⟩⟩ ⟨⟨false, 18128247065992563⟩, ⟨false, 18128247065992563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7813991015594880⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B3_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B3.c
      ⟨⟨false, 2467114699620406783⟩, ⟨false, 2467114699620406783⟩⟩ ⟨⟨false, 1950885750403648288⟩, ⟨false, 1950885750403648288⟩⟩ ⟨⟨false, 18128247065992563⟩, ⟨false, 18128247065992563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G4B3.highPanels =
      [some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21196564432416071⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17660428441482797⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11644221188171527⟩, ⟨false, 13180999758500999⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7813991015594880⟩]⟩,
      some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21196564432416071⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G4B3_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G4B3_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B3.c ⟨⟨false, 2467114699620406783⟩, ⟨false, 2467114699620406783⟩⟩ ⟨⟨false, 1950885750403648288⟩, ⟨false, 1950885750403648288⟩⟩ ⟨⟨false, 18128247065992563⟩, ⟨false, 18128247065992563⟩⟩ ⟨⟨false, 144569865059108377⟩, ⟨false, 144569865059108377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B3.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B3.c ⟨⟨false, 2467114699620406783⟩, ⟨false, 2467114699620406783⟩⟩ ⟨⟨false, 1950885750403648288⟩, ⟨false, 1950885750403648288⟩⟩ ⟨⟨false, 18128247065992563⟩, ⟨false, 18128247065992563⟩⟩ ⟨⟨false, 144569865059108377⟩, ⟨false, 144569865059108377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G4B3.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B3.c ⟨⟨false, 2467114699620406783⟩, ⟨false, 2467114699620406783⟩⟩ ⟨⟨false, 1950885750403648288⟩, ⟨false, 1950885750403648288⟩⟩ ⟨⟨false, 18128247065992563⟩, ⟨false, 18128247065992563⟩⟩ ⟨⟨false, 144569865059108377⟩, ⟨false, 144569865059108377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G4B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B3.c ⟨⟨false, 2467114699620406783⟩, ⟨false, 2467114699620406783⟩⟩ ⟨⟨false, 1950885750403648288⟩, ⟨false, 1950885750403648288⟩⟩ ⟨⟨false, 18128247065992563⟩, ⟨false, 18128247065992563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B3.highPanels)) (congrArg₂ List.append supCol3N5S12G4B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B3.c ⟨⟨false, 2467114699620406783⟩, ⟨false, 2467114699620406783⟩⟩ ⟨⟨false, 1950885750403648288⟩, ⟨false, 1950885750403648288⟩⟩ ⟨⟨false, 18128247065992563⟩, ⟨false, 18128247065992563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G4B3.highPanels)) (congrArg₂ List.append supCol3N5S12G4B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B3.c ⟨⟨false, 2467114699620406783⟩, ⟨false, 2467114699620406783⟩⟩ ⟨⟨false, 1950885750403648288⟩, ⟨false, 1950885750403648288⟩⟩ ⟨⟨false, 18128247065992563⟩, ⟨false, 18128247065992563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G4B3.highPanels))) = []))))))
    supCol3N5S12G4B3_fin

private theorem supCol3N5S12G4B4_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B4 =
      some (⟨⟨false, 2470548726846083957⟩, ⟨false, 2470548726846083957⟩⟩, ⟨⟨false, 1899545181272239558⟩, ⟨false, 1899545181272239558⟩⟩, ⟨⟨false, 18631054639944378⟩, ⟨false, 18631054639944378⟩⟩, ⟨⟨false, 146561057405768774⟩, ⟨false, 146561057405768774⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B4_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B4.c
      ⟨⟨false, 2470548726846083957⟩, ⟨false, 2470548726846083957⟩⟩ ⟨⟨false, 1899545181272239558⟩, ⟨false, 1899545181272239558⟩⟩ ⟨⟨false, 18631054639944378⟩, ⟨false, 18631054639944378⟩⟩ ⟨⟨false, 146561057405768774⟩, ⟨false, 146561057405768774⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨601, 3200⟩, [(⟨false, 8922379812400129⟩, ⟨false, 159482830000488883⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B4_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B4.c
      ⟨⟨false, 2470548726846083957⟩, ⟨false, 2470548726846083957⟩⟩ ⟨⟨false, 1899545181272239558⟩, ⟨false, 1899545181272239558⟩⟩ ⟨⟨false, 18631054639944378⟩, ⟨false, 18631054639944378⟩⟩ ⟨⟨false, 146561057405768774⟩, ⟨false, 146561057405768774⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G4B4.lowPanels =
      [some ⟨⟨601, 3200⟩, ⟨9, 25⟩, [(⟨false, 19589539906974545⟩, ⟨false, 37027000366471489⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B4_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B4.c
      ⟨⟨false, 2470548726846083957⟩, ⟨false, 2470548726846083957⟩⟩ ⟨⟨false, 1899545181272239558⟩, ⟨false, 1899545181272239558⟩⟩ ⟨⟨false, 18631054639944378⟩, ⟨false, 18631054639944378⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4566671326592283⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B4_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B4.c
      ⟨⟨false, 2470548726846083957⟩, ⟨false, 2470548726846083957⟩⟩ ⟨⟨false, 1899545181272239558⟩, ⟨false, 1899545181272239558⟩⟩ ⟨⟨false, 18631054639944378⟩, ⟨false, 18631054639944378⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G4B4.highPanels =
      [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 20732349961014927⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨601, 3200⟩, [(⟨false, 8922379812400129⟩, ⟨false, 159482830000488883⟩)]⟩,
      some ⟨⟨601, 3200⟩, ⟨9, 25⟩, [(⟨false, 19589539906974545⟩, ⟨false, 37027000366471489⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4566671326592283⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 20732349961014927⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G4B4_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G4B4_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B4.c ⟨⟨false, 2470548726846083957⟩, ⟨false, 2470548726846083957⟩⟩ ⟨⟨false, 1899545181272239558⟩, ⟨false, 1899545181272239558⟩⟩ ⟨⟨false, 18631054639944378⟩, ⟨false, 18631054639944378⟩⟩ ⟨⟨false, 146561057405768774⟩, ⟨false, 146561057405768774⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B4.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B4.c ⟨⟨false, 2470548726846083957⟩, ⟨false, 2470548726846083957⟩⟩ ⟨⟨false, 1899545181272239558⟩, ⟨false, 1899545181272239558⟩⟩ ⟨⟨false, 18631054639944378⟩, ⟨false, 18631054639944378⟩⟩ ⟨⟨false, 146561057405768774⟩, ⟨false, 146561057405768774⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G4B4.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B4_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B4.c ⟨⟨false, 2470548726846083957⟩, ⟨false, 2470548726846083957⟩⟩ ⟨⟨false, 1899545181272239558⟩, ⟨false, 1899545181272239558⟩⟩ ⟨⟨false, 18631054639944378⟩, ⟨false, 18631054639944378⟩⟩ ⟨⟨false, 146561057405768774⟩, ⟨false, 146561057405768774⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G4B4.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B4.c ⟨⟨false, 2470548726846083957⟩, ⟨false, 2470548726846083957⟩⟩ ⟨⟨false, 1899545181272239558⟩, ⟨false, 1899545181272239558⟩⟩ ⟨⟨false, 18631054639944378⟩, ⟨false, 18631054639944378⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B4.highPanels)) (congrArg₂ List.append supCol3N5S12G4B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B4.c ⟨⟨false, 2470548726846083957⟩, ⟨false, 2470548726846083957⟩⟩ ⟨⟨false, 1899545181272239558⟩, ⟨false, 1899545181272239558⟩⟩ ⟨⟨false, 18631054639944378⟩, ⟨false, 18631054639944378⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G4B4.highPanels)) (congrArg₂ List.append supCol3N5S12G4B4_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B4.c ⟨⟨false, 2470548726846083957⟩, ⟨false, 2470548726846083957⟩⟩ ⟨⟨false, 1899545181272239558⟩, ⟨false, 1899545181272239558⟩⟩ ⟨⟨false, 18631054639944378⟩, ⟨false, 18631054639944378⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G4B4.highPanels))) = []))))))
    supCol3N5S12G4B4_fin

private theorem supCol3N5S12G4B5_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B5 =
      some (⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩, ⟨⟨false, 1871000244865576498⟩, ⟨false, 1871000244865576498⟩⟩, ⟨⟨false, 18886927238157192⟩, ⟨false, 18886927238157192⟩⟩, ⟨⟨false, 147564035485670528⟩, ⟨false, 147564035485670528⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B5_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1871000244865576498⟩, ⟨false, 1871000244865576498⟩⟩ ⟨⟨false, 18886927238157192⟩, ⟨false, 18886927238157192⟩⟩ ⟨⟨false, 147564035485670528⟩, ⟨false, 147564035485670528⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6650815422388481⟩, ⟨false, 148474443321640228⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B5_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1871000244865576498⟩, ⟨false, 1871000244865576498⟩⟩ ⟨⟨false, 18886927238157192⟩, ⟨false, 18886927238157192⟩⟩ ⟨⟨false, 147564035485670528⟩, ⟨false, 147564035485670528⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G4B5.lowPanels =
      [some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 21960358693938450⟩, ⟨false, 48025591847614902⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B5_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1871000244865576498⟩, ⟨false, 1871000244865576498⟩⟩ ⟨⟨false, 18886927238157192⟩, ⟨false, 18886927238157192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B5.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4318800752712501⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B5_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1871000244865576498⟩, ⟨false, 1871000244865576498⟩⟩ ⟨⟨false, 18886927238157192⟩, ⟨false, 18886927238157192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G4B5.highPanels =
      [some ⟨⟨421, 700⟩, ⟨10421, 12288⟩, [⟨false, 11491404448442102⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B5_high2 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1871000244865576498⟩, ⟨false, 1871000244865576498⟩⟩ ⟨⟨false, 18886927238157192⟩, ⟨false, 18886927238157192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G4B5.highPanels =
      [some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9392467193782494⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6650815422388481⟩, ⟨false, 148474443321640228⟩)]⟩,
      some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 21960358693938450⟩, ⟨false, 48025591847614902⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4318800752712501⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨10421, 12288⟩, [⟨false, 11491404448442102⟩]⟩,
      some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9392467193782494⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G4B5_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G4B5_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1871000244865576498⟩, ⟨false, 1871000244865576498⟩⟩ ⟨⟨false, 18886927238157192⟩, ⟨false, 18886927238157192⟩⟩ ⟨⟨false, 147564035485670528⟩, ⟨false, 147564035485670528⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B5.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1871000244865576498⟩, ⟨false, 1871000244865576498⟩⟩ ⟨⟨false, 18886927238157192⟩, ⟨false, 18886927238157192⟩⟩ ⟨⟨false, 147564035485670528⟩, ⟨false, 147564035485670528⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G4B5.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B5_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1871000244865576498⟩, ⟨false, 1871000244865576498⟩⟩ ⟨⟨false, 18886927238157192⟩, ⟨false, 18886927238157192⟩⟩ ⟨⟨false, 147564035485670528⟩, ⟨false, 147564035485670528⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G4B5.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1871000244865576498⟩, ⟨false, 1871000244865576498⟩⟩ ⟨⟨false, 18886927238157192⟩, ⟨false, 18886927238157192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B5.highPanels)) (congrArg₂ List.append supCol3N5S12G4B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1871000244865576498⟩, ⟨false, 1871000244865576498⟩⟩ ⟨⟨false, 18886927238157192⟩, ⟨false, 18886927238157192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G4B5.highPanels)) (congrArg₂ List.append supCol3N5S12G4B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1871000244865576498⟩, ⟨false, 1871000244865576498⟩⟩ ⟨⟨false, 18886927238157192⟩, ⟨false, 18886927238157192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G4B5.highPanels)) (congrArg₂ List.append supCol3N5S12G4B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1871000244865576498⟩, ⟨false, 1871000244865576498⟩⟩ ⟨⟨false, 18886927238157192⟩, ⟨false, 18886927238157192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G4B5.highPanels))) = []))))))))
    supCol3N5S12G4B5_fin

private theorem supCol3N5S12G4B6_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B6 =
      some (⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩, ⟨⟨false, 1855985905365611886⟩, ⟨false, 1855985905365611886⟩⟩, ⟨⟨false, 19015956510830493⟩, ⟨false, 19015956510830493⟩⟩, ⟨⟨false, 148067231999538170⟩, ⟨false, 148067231999538170⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B6_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1855985905365611886⟩, ⟨false, 1855985905365611886⟩⟩ ⟨⟨false, 19015956510830493⟩, ⟨false, 19015956510830493⟩⟩ ⟨⟨false, 148067231999538170⟩, ⟨false, 148067231999538170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B6.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4653184958882107⟩, ⟨false, 135468563796698126⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B6_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1855985905365611886⟩, ⟨false, 1855985905365611886⟩⟩ ⟨⟨false, 19015956510830493⟩, ⟨false, 19015956510830493⟩⟩ ⟨⟨false, 148067231999538170⟩, ⟨false, 148067231999538170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G4B6.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20024532766710681⟩, ⟨false, 57538743088168286⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B6_low2 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1855985905365611886⟩, ⟨false, 1855985905365611886⟩⟩ ⟨⟨false, 19015956510830493⟩, ⟨false, 19015956510830493⟩⟩ ⟨⟨false, 148067231999538170⟩, ⟨false, 148067231999538170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G4B6.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3960450353065465⟩, ⟨false, 3482256044461317⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B6_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1855985905365611886⟩, ⟨false, 1855985905365611886⟩⟩ ⟨⟨false, 19015956510830493⟩, ⟨false, 19015956510830493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B6.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4321926129906936⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B6_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1855985905365611886⟩, ⟨false, 1855985905365611886⟩⟩ ⟨⟨false, 19015956510830493⟩, ⟨false, 19015956510830493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G4B6.highPanels =
      [some ⟨⟨421, 700⟩, ⟨2539, 3072⟩, [⟨false, 9564136802366927⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B6_high2 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1855985905365611886⟩, ⟨false, 1855985905365611886⟩⟩ ⟨⟨false, 19015956510830493⟩, ⟨false, 19015956510830493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G4B6.highPanels =
      [some ⟨⟨2539, 3072⟩, ⟨1023, 1024⟩, [⟨false, 11300944314119260⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B6_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B6 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4653184958882107⟩, ⟨false, 135468563796698126⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20024532766710681⟩, ⟨false, 57538743088168286⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3960450353065465⟩, ⟨false, 3482256044461317⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4321926129906936⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨2539, 3072⟩, [⟨false, 9564136802366927⟩]⟩,
      some ⟨⟨2539, 3072⟩, ⟨1023, 1024⟩, [⟨false, 11300944314119260⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G4B6_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B6 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G4B6_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1855985905365611886⟩, ⟨false, 1855985905365611886⟩⟩ ⟨⟨false, 19015956510830493⟩, ⟨false, 19015956510830493⟩⟩ ⟨⟨false, 148067231999538170⟩, ⟨false, 148067231999538170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B6.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B6_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1855985905365611886⟩, ⟨false, 1855985905365611886⟩⟩ ⟨⟨false, 19015956510830493⟩, ⟨false, 19015956510830493⟩⟩ ⟨⟨false, 148067231999538170⟩, ⟨false, 148067231999538170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G4B6.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B6_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1855985905365611886⟩, ⟨false, 1855985905365611886⟩⟩ ⟨⟨false, 19015956510830493⟩, ⟨false, 19015956510830493⟩⟩ ⟨⟨false, 148067231999538170⟩, ⟨false, 148067231999538170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G4B6.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B6_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1855985905365611886⟩, ⟨false, 1855985905365611886⟩⟩ ⟨⟨false, 19015956510830493⟩, ⟨false, 19015956510830493⟩⟩ ⟨⟨false, 148067231999538170⟩, ⟨false, 148067231999538170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G4B6.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1855985905365611886⟩, ⟨false, 1855985905365611886⟩⟩ ⟨⟨false, 19015956510830493⟩, ⟨false, 19015956510830493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B6.highPanels)) (congrArg₂ List.append supCol3N5S12G4B6_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1855985905365611886⟩, ⟨false, 1855985905365611886⟩⟩ ⟨⟨false, 19015956510830493⟩, ⟨false, 19015956510830493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G4B6.highPanels)) (congrArg₂ List.append supCol3N5S12G4B6_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1855985905365611886⟩, ⟨false, 1855985905365611886⟩⟩ ⟨⟨false, 19015956510830493⟩, ⟨false, 19015956510830493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G4B6.highPanels)) (congrArg₂ List.append supCol3N5S12G4B6_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1855985905365611886⟩, ⟨false, 1855985905365611886⟩⟩ ⟨⟨false, 19015956510830493⟩, ⟨false, 19015956510830493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G4B6.highPanels))) = []))))))))
    supCol3N5S12G4B6_fin

private theorem supCol3N5S12G4B7_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B7 =
      some (⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩, ⟨⟨false, 1850368103879787525⟩, ⟨false, 1850368103879787525⟩⟩, ⟨⟨false, 19089136927643991⟩, ⟨false, 19089136927643991⟩⟩, ⟨⟨false, 148351867087224199⟩, ⟨false, 148351867087224199⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B7_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B7.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1850368103879787525⟩, ⟨false, 1850368103879787525⟩⟩ ⟨⟨false, 19089136927643991⟩, ⟨false, 19089136927643991⟩⟩ ⟨⟨false, 148351867087224199⟩, ⟨false, 148351867087224199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B7.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4661922801241537⟩, ⟨false, 135468563796698126⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B7_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B7.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1850368103879787525⟩, ⟨false, 1850368103879787525⟩⟩ ⟨⟨false, 19089136927643991⟩, ⟨false, 19089136927643991⟩⟩ ⟨⟨false, 148351867087224199⟩, ⟨false, 148351867087224199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G4B7.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20059426256529777⟩, ⟨false, 57538743088168286⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B7_low2 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B7.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1850368103879787525⟩, ⟨false, 1850368103879787525⟩⟩ ⟨⟨false, 19089136927643991⟩, ⟨false, 19089136927643991⟩⟩ ⟨⟨false, 148351867087224199⟩, ⟨false, 148351867087224199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G4B7.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3966733139266561⟩, ⟨false, 3482256044461317⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B7_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B7.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1850368103879787525⟩, ⟨false, 1850368103879787525⟩⟩ ⟨⟨false, 19089136927643991⟩, ⟨false, 19089136927643991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G4B7.highPanels =
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 4129120170050260⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B7_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B7.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1850368103879787525⟩, ⟨false, 1850368103879787525⟩⟩ ⟨⟨false, 19089136927643991⟩, ⟨false, 19089136927643991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G4B7.highPanels =
      [some ⟨⟨102, 175⟩, ⟨4813, 6144⟩, [⟨false, 6310676313954829⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B7_high2 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B7.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1850368103879787525⟩, ⟨false, 1850368103879787525⟩⟩ ⟨⟨false, 19089136927643991⟩, ⟨false, 19089136927643991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G4B7.highPanels =
      [some ⟨⟨4813, 6144⟩, ⟨1023, 1024⟩, [⟨false, 14707639989138724⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G4B7_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B7 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4661922801241537⟩, ⟨false, 135468563796698126⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20059426256529777⟩, ⟨false, 57538743088168286⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3966733139266561⟩, ⟨false, 3482256044461317⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 4129120170050260⟩]⟩,
      some ⟨⟨102, 175⟩, ⟨4813, 6144⟩, [⟨false, 6310676313954829⟩]⟩,
      some ⟨⟨4813, 6144⟩, ⟨1023, 1024⟩, [⟨false, 14707639989138724⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G4B7_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨11929, 12800⟩ ⟨597321, 640000⟩ supCol3N5S12G4B7 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G4B7_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B7.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1850368103879787525⟩, ⟨false, 1850368103879787525⟩⟩ ⟨⟨false, 19089136927643991⟩, ⟨false, 19089136927643991⟩⟩ ⟨⟨false, 148351867087224199⟩, ⟨false, 148351867087224199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B7.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B7_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B7.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1850368103879787525⟩, ⟨false, 1850368103879787525⟩⟩ ⟨⟨false, 19089136927643991⟩, ⟨false, 19089136927643991⟩⟩ ⟨⟨false, 148351867087224199⟩, ⟨false, 148351867087224199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G4B7.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B7_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B7.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1850368103879787525⟩, ⟨false, 1850368103879787525⟩⟩ ⟨⟨false, 19089136927643991⟩, ⟨false, 19089136927643991⟩⟩ ⟨⟨false, 148351867087224199⟩, ⟨false, 148351867087224199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G4B7.lowPanels)) (congrArg₂ List.append supCol3N5S12G4B7_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B7.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1850368103879787525⟩, ⟨false, 1850368103879787525⟩⟩ ⟨⟨false, 19089136927643991⟩, ⟨false, 19089136927643991⟩⟩ ⟨⟨false, 148351867087224199⟩, ⟨false, 148351867087224199⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G4B7.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B7.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1850368103879787525⟩, ⟨false, 1850368103879787525⟩⟩ ⟨⟨false, 19089136927643991⟩, ⟨false, 19089136927643991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G4B7.highPanels)) (congrArg₂ List.append supCol3N5S12G4B7_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B7.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1850368103879787525⟩, ⟨false, 1850368103879787525⟩⟩ ⟨⟨false, 19089136927643991⟩, ⟨false, 19089136927643991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G4B7.highPanels)) (congrArg₂ List.append supCol3N5S12G4B7_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B7.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1850368103879787525⟩, ⟨false, 1850368103879787525⟩⟩ ⟨⟨false, 19089136927643991⟩, ⟨false, 19089136927643991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G4B7.highPanels)) (congrArg₂ List.append supCol3N5S12G4B7_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G4B7.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1850368103879787525⟩, ⟨false, 1850368103879787525⟩⟩ ⟨⟨false, 19089136927643991⟩, ⟨false, 19089136927643991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G4B7.highPanels))) = []))))))))
    supCol3N5S12G4B7_fin

private theorem supCol3N5S12G4_ok :
    checkSupportHGroupSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ supCol3N5S12G4 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S12G4_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S12G4B0, supCol3N5S12G4B1, supCol3N5S12G4B2, supCol3N5S12G4B3, supCol3N5S12G4B4, supCol3N5S12G4B5, supCol3N5S12G4B6, supCol3N5S12G4B7] at hsc
  cases hsc with
  | head => exact supCol3N5S12G4B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S12G4B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S12G4B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S12G4B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S12G4B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S12G4B5_ok
            | tail _ hsc =>
              cases hsc with
              | head => exact supCol3N5S12G4B6_ok
              | tail _ hsc =>
                cases hsc with
                | head => exact supCol3N5S12G4B7_ok
                | tail _ hsc =>
                  nomatch hsc

private theorem supCol3N5S12G5_head :
    checkSupportHGroupHeader ⟨155, 128⟩ supCol3N5S12G5 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G5B0_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B0 =
      some (⟨⟨false, 2431559230018561202⟩, ⟨false, 2431559230018561202⟩⟩, ⟨⟨false, 2166303089451412300⟩, ⟨false, 2166303089451412300⟩⟩, ⟨⟨false, 12627887775213187⟩, ⟨false, 12627887775213187⟩⟩, ⟨⟨false, 120660529477560296⟩, ⟨false, 120660529477560296⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B0_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B0.c
      ⟨⟨false, 2431559230018561202⟩, ⟨false, 2431559230018561202⟩⟩ ⟨⟨false, 2166303089451412300⟩, ⟨false, 2166303089451412300⟩⟩ ⟨⟨false, 12627887775213187⟩, ⟨false, 12627887775213187⟩⟩ ⟨⟨false, 120660529477560296⟩, ⟨false, 120660529477560296⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G5B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 30362518836178222⟩, ⟨false, 190354876329869232⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B0_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B0.c
      ⟨⟨false, 2431559230018561202⟩, ⟨false, 2431559230018561202⟩⟩ ⟨⟨false, 2166303089451412300⟩, ⟨false, 2166303089451412300⟩⟩ ⟨⟨false, 12627887775213187⟩, ⟨false, 12627887775213187⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G5B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨203, 256⟩, [⟨false, 13910464178497786⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B0_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B0.c
      ⟨⟨false, 2431559230018561202⟩, ⟨false, 2431559230018561202⟩⟩ ⟨⟨false, 2166303089451412300⟩, ⟨false, 2166303089451412300⟩⟩ ⟨⟨false, 12627887775213187⟩, ⟨false, 12627887775213187⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G5B0.highPanels =
      [some ⟨⟨203, 256⟩, ⟨1023, 1024⟩, [⟨false, 15923305464622708⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 30362518836178222⟩, ⟨false, 190354876329869232⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨203, 256⟩, [⟨false, 13910464178497786⟩]⟩,
      some ⟨⟨203, 256⟩, ⟨1023, 1024⟩, [⟨false, 15923305464622708⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G5B0_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G5B0_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B0.c ⟨⟨false, 2431559230018561202⟩, ⟨false, 2431559230018561202⟩⟩ ⟨⟨false, 2166303089451412300⟩, ⟨false, 2166303089451412300⟩⟩ ⟨⟨false, 12627887775213187⟩, ⟨false, 12627887775213187⟩⟩ ⟨⟨false, 120660529477560296⟩, ⟨false, 120660529477560296⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G5B0.lowPanels)) (congrArg₂ List.append supCol3N5S12G5B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B0.c ⟨⟨false, 2431559230018561202⟩, ⟨false, 2431559230018561202⟩⟩ ⟨⟨false, 2166303089451412300⟩, ⟨false, 2166303089451412300⟩⟩ ⟨⟨false, 12627887775213187⟩, ⟨false, 12627887775213187⟩⟩ ⟨⟨false, 120660529477560296⟩, ⟨false, 120660529477560296⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S12G5B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B0.c ⟨⟨false, 2431559230018561202⟩, ⟨false, 2431559230018561202⟩⟩ ⟨⟨false, 2166303089451412300⟩, ⟨false, 2166303089451412300⟩⟩ ⟨⟨false, 12627887775213187⟩, ⟨false, 12627887775213187⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G5B0.highPanels)) (congrArg₂ List.append supCol3N5S12G5B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B0.c ⟨⟨false, 2431559230018561202⟩, ⟨false, 2431559230018561202⟩⟩ ⟨⟨false, 2166303089451412300⟩, ⟨false, 2166303089451412300⟩⟩ ⟨⟨false, 12627887775213187⟩, ⟨false, 12627887775213187⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G5B0.highPanels)) (congrArg₂ List.append supCol3N5S12G5B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B0.c ⟨⟨false, 2431559230018561202⟩, ⟨false, 2431559230018561202⟩⟩ ⟨⟨false, 2166303089451412300⟩, ⟨false, 2166303089451412300⟩⟩ ⟨⟨false, 12627887775213187⟩, ⟨false, 12627887775213187⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G5B0.highPanels))) = []))))))
    supCol3N5S12G5B0_fin

private theorem supCol3N5S12G5B1_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B1 =
      some (⟨⟨false, 2449399517147162241⟩, ⟨false, 2449399517147162241⟩⟩, ⟨⟨false, 2120585994032187318⟩, ⟨false, 2120585994032187318⟩⟩, ⟨⟨false, 15427186405733983⟩, ⟨false, 15427186405733983⟩⟩, ⟨⟨false, 133365418916408460⟩, ⟨false, 133365418916408460⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B1_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B1.c
      ⟨⟨false, 2449399517147162241⟩, ⟨false, 2449399517147162241⟩⟩ ⟨⟨false, 2120585994032187318⟩, ⟨false, 2120585994032187318⟩⟩ ⟨⟨false, 15427186405733983⟩, ⟨false, 15427186405733983⟩⟩ ⟨⟨false, 133365418916408460⟩, ⟨false, 133365418916408460⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G5B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4169, 12800⟩, [(⟨false, 24651318451693228⟩, ⟨false, 192824007540754187⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B1_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B1.c
      ⟨⟨false, 2449399517147162241⟩, ⟨false, 2449399517147162241⟩⟩ ⟨⟨false, 2120585994032187318⟩, ⟨false, 2120585994032187318⟩⟩ ⟨⟨false, 15427186405733983⟩, ⟨false, 15427186405733983⟩⟩ ⟨⟨false, 133365418916408460⟩, ⟨false, 133365418916408460⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G5B1.lowPanels =
      [some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 4063864203997287⟩, ⟨false, 3019902694502071⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B1_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B1.c
      ⟨⟨false, 2449399517147162241⟩, ⟨false, 2449399517147162241⟩⟩ ⟨⟨false, 2120585994032187318⟩, ⟨false, 2120585994032187318⟩⟩ ⟨⟨false, 15427186405733983⟩, ⟨false, 15427186405733983⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G5B1.highPanels =
      [some ⟨⟨37, 100⟩, ⟨2903, 3584⟩, [⟨false, 13884208067254973⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B1_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B1.c
      ⟨⟨false, 2449399517147162241⟩, ⟨false, 2449399517147162241⟩⟩ ⟨⟨false, 2120585994032187318⟩, ⟨false, 2120585994032187318⟩⟩ ⟨⟨false, 15427186405733983⟩, ⟨false, 15427186405733983⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G5B1.highPanels =
      [some ⟨⟨2903, 3584⟩, ⟨1023, 1024⟩, [⟨false, 12589906339784522⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4169, 12800⟩, [(⟨false, 24651318451693228⟩, ⟨false, 192824007540754187⟩)]⟩,
      some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 4063864203997287⟩, ⟨false, 3019902694502071⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨2903, 3584⟩, [⟨false, 13884208067254973⟩]⟩,
      some ⟨⟨2903, 3584⟩, ⟨1023, 1024⟩, [⟨false, 12589906339784522⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G5B1_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G5B1_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B1.c ⟨⟨false, 2449399517147162241⟩, ⟨false, 2449399517147162241⟩⟩ ⟨⟨false, 2120585994032187318⟩, ⟨false, 2120585994032187318⟩⟩ ⟨⟨false, 15427186405733983⟩, ⟨false, 15427186405733983⟩⟩ ⟨⟨false, 133365418916408460⟩, ⟨false, 133365418916408460⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G5B1.lowPanels)) (congrArg₂ List.append supCol3N5S12G5B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B1.c ⟨⟨false, 2449399517147162241⟩, ⟨false, 2449399517147162241⟩⟩ ⟨⟨false, 2120585994032187318⟩, ⟨false, 2120585994032187318⟩⟩ ⟨⟨false, 15427186405733983⟩, ⟨false, 15427186405733983⟩⟩ ⟨⟨false, 133365418916408460⟩, ⟨false, 133365418916408460⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G5B1.lowPanels)) (congrArg₂ List.append supCol3N5S12G5B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B1.c ⟨⟨false, 2449399517147162241⟩, ⟨false, 2449399517147162241⟩⟩ ⟨⟨false, 2120585994032187318⟩, ⟨false, 2120585994032187318⟩⟩ ⟨⟨false, 15427186405733983⟩, ⟨false, 15427186405733983⟩⟩ ⟨⟨false, 133365418916408460⟩, ⟨false, 133365418916408460⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G5B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B1.c ⟨⟨false, 2449399517147162241⟩, ⟨false, 2449399517147162241⟩⟩ ⟨⟨false, 2120585994032187318⟩, ⟨false, 2120585994032187318⟩⟩ ⟨⟨false, 15427186405733983⟩, ⟨false, 15427186405733983⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G5B1.highPanels)) (congrArg₂ List.append supCol3N5S12G5B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B1.c ⟨⟨false, 2449399517147162241⟩, ⟨false, 2449399517147162241⟩⟩ ⟨⟨false, 2120585994032187318⟩, ⟨false, 2120585994032187318⟩⟩ ⟨⟨false, 15427186405733983⟩, ⟨false, 15427186405733983⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G5B1.highPanels)) (congrArg₂ List.append supCol3N5S12G5B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B1.c ⟨⟨false, 2449399517147162241⟩, ⟨false, 2449399517147162241⟩⟩ ⟨⟨false, 2120585994032187318⟩, ⟨false, 2120585994032187318⟩⟩ ⟨⟨false, 15427186405733983⟩, ⟨false, 15427186405733983⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G5B1.highPanels))) = []))))))
    supCol3N5S12G5B1_fin

private theorem supCol3N5S12G5B2_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B2 =
      some (⟨⟨false, 2460995703780752916⟩, ⟨false, 2460995703780752916⟩⟩, ⟨⟨false, 2037527549115629763⟩, ⟨false, 2037527549115629763⟩⟩, ⟨⟨false, 17182905663519945⟩, ⟨false, 17182905663519945⟩⟩, ⟨⟨false, 140749925225923042⟩, ⟨false, 140749925225923042⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B2_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B2.c
      ⟨⟨false, 2460995703780752916⟩, ⟨false, 2460995703780752916⟩⟩ ⟨⟨false, 2037527549115629763⟩, ⟨false, 2037527549115629763⟩⟩ ⟨⟨false, 17182905663519945⟩, ⟨false, 17182905663519945⟩⟩ ⟨⟨false, 140749925225923042⟩, ⟨false, 140749925225923042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G5B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17224037517538333⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B2_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B2.c
      ⟨⟨false, 2460995703780752916⟩, ⟨false, 2460995703780752916⟩⟩ ⟨⟨false, 2037527549115629763⟩, ⟨false, 2037527549115629763⟩⟩ ⟨⟨false, 17182905663519945⟩, ⟨false, 17182905663519945⟩⟩ ⟨⟨false, 140749925225923042⟩, ⟨false, 140749925225923042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G5B2.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11768003938210092⟩, ⟨false, 13209909593652260⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B2_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B2.c
      ⟨⟨false, 2460995703780752916⟩, ⟨false, 2460995703780752916⟩⟩ ⟨⟨false, 2037527549115629763⟩, ⟨false, 2037527549115629763⟩⟩ ⟨⟨false, 17182905663519945⟩, ⟨false, 17182905663519945⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G5B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 8573226984886310⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B2_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B2.c
      ⟨⟨false, 2460995703780752916⟩, ⟨false, 2460995703780752916⟩⟩ ⟨⟨false, 2037527549115629763⟩, ⟨false, 2037527549115629763⟩⟩ ⟨⟨false, 17182905663519945⟩, ⟨false, 17182905663519945⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G5B2.highPanels =
      [some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 20703614764557459⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17224037517538333⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11768003938210092⟩, ⟨false, 13209909593652260⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 8573226984886310⟩]⟩,
      some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 20703614764557459⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G5B2_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G5B2_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B2.c ⟨⟨false, 2460995703780752916⟩, ⟨false, 2460995703780752916⟩⟩ ⟨⟨false, 2037527549115629763⟩, ⟨false, 2037527549115629763⟩⟩ ⟨⟨false, 17182905663519945⟩, ⟨false, 17182905663519945⟩⟩ ⟨⟨false, 140749925225923042⟩, ⟨false, 140749925225923042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G5B2.lowPanels)) (congrArg₂ List.append supCol3N5S12G5B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B2.c ⟨⟨false, 2460995703780752916⟩, ⟨false, 2460995703780752916⟩⟩ ⟨⟨false, 2037527549115629763⟩, ⟨false, 2037527549115629763⟩⟩ ⟨⟨false, 17182905663519945⟩, ⟨false, 17182905663519945⟩⟩ ⟨⟨false, 140749925225923042⟩, ⟨false, 140749925225923042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G5B2.lowPanels)) (congrArg₂ List.append supCol3N5S12G5B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B2.c ⟨⟨false, 2460995703780752916⟩, ⟨false, 2460995703780752916⟩⟩ ⟨⟨false, 2037527549115629763⟩, ⟨false, 2037527549115629763⟩⟩ ⟨⟨false, 17182905663519945⟩, ⟨false, 17182905663519945⟩⟩ ⟨⟨false, 140749925225923042⟩, ⟨false, 140749925225923042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G5B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B2.c ⟨⟨false, 2460995703780752916⟩, ⟨false, 2460995703780752916⟩⟩ ⟨⟨false, 2037527549115629763⟩, ⟨false, 2037527549115629763⟩⟩ ⟨⟨false, 17182905663519945⟩, ⟨false, 17182905663519945⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G5B2.highPanels)) (congrArg₂ List.append supCol3N5S12G5B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B2.c ⟨⟨false, 2460995703780752916⟩, ⟨false, 2460995703780752916⟩⟩ ⟨⟨false, 2037527549115629763⟩, ⟨false, 2037527549115629763⟩⟩ ⟨⟨false, 17182905663519945⟩, ⟨false, 17182905663519945⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G5B2.highPanels)) (congrArg₂ List.append supCol3N5S12G5B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B2.c ⟨⟨false, 2460995703780752916⟩, ⟨false, 2460995703780752916⟩⟩ ⟨⟨false, 2037527549115629763⟩, ⟨false, 2037527549115629763⟩⟩ ⟨⟨false, 17182905663519945⟩, ⟨false, 17182905663519945⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G5B2.highPanels))) = []))))))
    supCol3N5S12G5B2_fin

private theorem supCol3N5S12G5B3_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B3 =
      some (⟨⟨false, 2467462807864870793⟩, ⟨false, 2467462807864870793⟩⟩, ⟨⟨false, 1958112468262264990⟩, ⟨false, 1958112468262264990⟩⟩, ⟨⟨false, 18140214629331892⟩, ⟨false, 18140214629331892⟩⟩, ⟨⟨false, 144617576885869796⟩, ⟨false, 144617576885869796⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B3_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B3.c
      ⟨⟨false, 2467462807864870793⟩, ⟨false, 2467462807864870793⟩⟩ ⟨⟨false, 1958112468262264990⟩, ⟨false, 1958112468262264990⟩⟩ ⟨⟨false, 18140214629331892⟩, ⟨false, 18140214629331892⟩⟩ ⟨⟨false, 144617576885869796⟩, ⟨false, 144617576885869796⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G5B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17665883805232441⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B3_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B3.c
      ⟨⟨false, 2467462807864870793⟩, ⟨false, 2467462807864870793⟩⟩ ⟨⟨false, 1958112468262264990⟩, ⟨false, 1958112468262264990⟩⟩ ⟨⟨false, 18140214629331892⟩, ⟨false, 18140214629331892⟩⟩ ⟨⟨false, 144617576885869796⟩, ⟨false, 144617576885869796⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G5B3.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11649769007799706⟩, ⟨false, 13180999758500999⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B3_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B3.c
      ⟨⟨false, 2467462807864870793⟩, ⟨false, 2467462807864870793⟩⟩ ⟨⟨false, 1958112468262264990⟩, ⟨false, 1958112468262264990⟩⟩ ⟨⟨false, 18140214629331892⟩, ⟨false, 18140214629331892⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G5B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7809422939109798⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B3_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B3.c
      ⟨⟨false, 2467462807864870793⟩, ⟨false, 2467462807864870793⟩⟩ ⟨⟨false, 1958112468262264990⟩, ⟨false, 1958112468262264990⟩⟩ ⟨⟨false, 18140214629331892⟩, ⟨false, 18140214629331892⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G5B3.highPanels =
      [some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21218880768208723⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17665883805232441⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11649769007799706⟩, ⟨false, 13180999758500999⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7809422939109798⟩]⟩,
      some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21218880768208723⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G5B3_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G5B3_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B3.c ⟨⟨false, 2467462807864870793⟩, ⟨false, 2467462807864870793⟩⟩ ⟨⟨false, 1958112468262264990⟩, ⟨false, 1958112468262264990⟩⟩ ⟨⟨false, 18140214629331892⟩, ⟨false, 18140214629331892⟩⟩ ⟨⟨false, 144617576885869796⟩, ⟨false, 144617576885869796⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G5B3.lowPanels)) (congrArg₂ List.append supCol3N5S12G5B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B3.c ⟨⟨false, 2467462807864870793⟩, ⟨false, 2467462807864870793⟩⟩ ⟨⟨false, 1958112468262264990⟩, ⟨false, 1958112468262264990⟩⟩ ⟨⟨false, 18140214629331892⟩, ⟨false, 18140214629331892⟩⟩ ⟨⟨false, 144617576885869796⟩, ⟨false, 144617576885869796⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G5B3.lowPanels)) (congrArg₂ List.append supCol3N5S12G5B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B3.c ⟨⟨false, 2467462807864870793⟩, ⟨false, 2467462807864870793⟩⟩ ⟨⟨false, 1958112468262264990⟩, ⟨false, 1958112468262264990⟩⟩ ⟨⟨false, 18140214629331892⟩, ⟨false, 18140214629331892⟩⟩ ⟨⟨false, 144617576885869796⟩, ⟨false, 144617576885869796⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G5B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B3.c ⟨⟨false, 2467462807864870793⟩, ⟨false, 2467462807864870793⟩⟩ ⟨⟨false, 1958112468262264990⟩, ⟨false, 1958112468262264990⟩⟩ ⟨⟨false, 18140214629331892⟩, ⟨false, 18140214629331892⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G5B3.highPanels)) (congrArg₂ List.append supCol3N5S12G5B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B3.c ⟨⟨false, 2467462807864870793⟩, ⟨false, 2467462807864870793⟩⟩ ⟨⟨false, 1958112468262264990⟩, ⟨false, 1958112468262264990⟩⟩ ⟨⟨false, 18140214629331892⟩, ⟨false, 18140214629331892⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G5B3.highPanels)) (congrArg₂ List.append supCol3N5S12G5B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B3.c ⟨⟨false, 2467462807864870793⟩, ⟨false, 2467462807864870793⟩⟩ ⟨⟨false, 1958112468262264990⟩, ⟨false, 1958112468262264990⟩⟩ ⟨⟨false, 18140214629331892⟩, ⟨false, 18140214629331892⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G5B3.highPanels))) = []))))))
    supCol3N5S12G5B3_fin

private theorem supCol3N5S12G5B4_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B4 =
      some (⟨⟨false, 2470863612598760366⟩, ⟨false, 2470863612598760366⟩⟩, ⟨⟨false, 1907783690783007592⟩, ⟨false, 1907783690783007592⟩⟩, ⟨⟨false, 18637352363808802⟩, ⟨false, 18637352363808802⟩⟩, ⟨⟨false, 146585825812629033⟩, ⟨false, 146585825812629033⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B4_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B4.c
      ⟨⟨false, 2470863612598760366⟩, ⟨false, 2470863612598760366⟩⟩ ⟨⟨false, 1907783690783007592⟩, ⟨false, 1907783690783007592⟩⟩ ⟨⟨false, 18637352363808802⟩, ⟨false, 18637352363808802⟩⟩ ⟨⟨false, 146585825812629033⟩, ⟨false, 146585825812629033⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G5B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨601, 3200⟩, [(⟨false, 8923830674205543⟩, ⟨false, 159482830000488883⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B4_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B4.c
      ⟨⟨false, 2470863612598760366⟩, ⟨false, 2470863612598760366⟩⟩ ⟨⟨false, 1907783690783007592⟩, ⟨false, 1907783690783007592⟩⟩ ⟨⟨false, 18637352363808802⟩, ⟨false, 18637352363808802⟩⟩ ⟨⟨false, 146585825812629033⟩, ⟨false, 146585825812629033⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G5B4.lowPanels =
      [some ⟨⟨601, 3200⟩, ⟨9, 25⟩, [(⟨false, 19571357818992026⟩, ⟨false, 37024689929559879⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B4_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B4.c
      ⟨⟨false, 2470863612598760366⟩, ⟨false, 2470863612598760366⟩⟩ ⟨⟨false, 1907783690783007592⟩, ⟨false, 1907783690783007592⟩⟩ ⟨⟨false, 18637352363808802⟩, ⟨false, 18637352363808802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G5B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4572747651537805⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B4_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B4.c
      ⟨⟨false, 2470863612598760366⟩, ⟨false, 2470863612598760366⟩⟩ ⟨⟨false, 1907783690783007592⟩, ⟨false, 1907783690783007592⟩⟩ ⟨⟨false, 18637352363808802⟩, ⟨false, 18637352363808802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G5B4.highPanels =
      [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 20728429327869101⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨601, 3200⟩, [(⟨false, 8923830674205543⟩, ⟨false, 159482830000488883⟩)]⟩,
      some ⟨⟨601, 3200⟩, ⟨9, 25⟩, [(⟨false, 19571357818992026⟩, ⟨false, 37024689929559879⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4572747651537805⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 20728429327869101⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G5B4_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G5B4_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B4.c ⟨⟨false, 2470863612598760366⟩, ⟨false, 2470863612598760366⟩⟩ ⟨⟨false, 1907783690783007592⟩, ⟨false, 1907783690783007592⟩⟩ ⟨⟨false, 18637352363808802⟩, ⟨false, 18637352363808802⟩⟩ ⟨⟨false, 146585825812629033⟩, ⟨false, 146585825812629033⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G5B4.lowPanels)) (congrArg₂ List.append supCol3N5S12G5B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B4.c ⟨⟨false, 2470863612598760366⟩, ⟨false, 2470863612598760366⟩⟩ ⟨⟨false, 1907783690783007592⟩, ⟨false, 1907783690783007592⟩⟩ ⟨⟨false, 18637352363808802⟩, ⟨false, 18637352363808802⟩⟩ ⟨⟨false, 146585825812629033⟩, ⟨false, 146585825812629033⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G5B4.lowPanels)) (congrArg₂ List.append supCol3N5S12G5B4_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B4.c ⟨⟨false, 2470863612598760366⟩, ⟨false, 2470863612598760366⟩⟩ ⟨⟨false, 1907783690783007592⟩, ⟨false, 1907783690783007592⟩⟩ ⟨⟨false, 18637352363808802⟩, ⟨false, 18637352363808802⟩⟩ ⟨⟨false, 146585825812629033⟩, ⟨false, 146585825812629033⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G5B4.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B4.c ⟨⟨false, 2470863612598760366⟩, ⟨false, 2470863612598760366⟩⟩ ⟨⟨false, 1907783690783007592⟩, ⟨false, 1907783690783007592⟩⟩ ⟨⟨false, 18637352363808802⟩, ⟨false, 18637352363808802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G5B4.highPanels)) (congrArg₂ List.append supCol3N5S12G5B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B4.c ⟨⟨false, 2470863612598760366⟩, ⟨false, 2470863612598760366⟩⟩ ⟨⟨false, 1907783690783007592⟩, ⟨false, 1907783690783007592⟩⟩ ⟨⟨false, 18637352363808802⟩, ⟨false, 18637352363808802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G5B4.highPanels)) (congrArg₂ List.append supCol3N5S12G5B4_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B4.c ⟨⟨false, 2470863612598760366⟩, ⟨false, 2470863612598760366⟩⟩ ⟨⟨false, 1907783690783007592⟩, ⟨false, 1907783690783007592⟩⟩ ⟨⟨false, 18637352363808802⟩, ⟨false, 18637352363808802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G5B4.highPanels))) = []))))))
    supCol3N5S12G5B4_fin

private theorem supCol3N5S12G5B5_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B5 =
      some (⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩, ⟨⟨false, 1879797101825062468⟩, ⟨false, 1879797101825062468⟩⟩, ⟨⟨false, 18890358217103280⟩, ⟨false, 18890358217103280⟩⟩, ⟨⟨false, 147577438039237654⟩, ⟨false, 147577438039237654⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B5_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1879797101825062468⟩, ⟨false, 1879797101825062468⟩⟩ ⟨⟨false, 18890358217103280⟩, ⟨false, 18890358217103280⟩⟩ ⟨⟨false, 147577438039237654⟩, ⟨false, 147577438039237654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G5B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6651401240542713⟩, ⟨false, 148474443321640228⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B5_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1879797101825062468⟩, ⟨false, 1879797101825062468⟩⟩ ⟨⟨false, 18890358217103280⟩, ⟨false, 18890358217103280⟩⟩ ⟨⟨false, 147577438039237654⟩, ⟨false, 147577438039237654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G5B5.lowPanels =
      [some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 21963027857461017⟩, ⟨false, 48025591847614902⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B5_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1879797101825062468⟩, ⟨false, 1879797101825062468⟩⟩ ⟨⟨false, 18890358217103280⟩, ⟨false, 18890358217103280⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G5B5.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4325208478606013⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B5_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1879797101825062468⟩, ⟨false, 1879797101825062468⟩⟩ ⟨⟨false, 18890358217103280⟩, ⟨false, 18890358217103280⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G5B5.highPanels =
      [some ⟨⟨421, 700⟩, ⟨10421, 12288⟩, [⟨false, 11491404448442102⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B5_high2 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1879797101825062468⟩, ⟨false, 1879797101825062468⟩⟩ ⟨⟨false, 18890358217103280⟩, ⟨false, 18890358217103280⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G5B5.highPanels =
      [some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9392467193782494⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6651401240542713⟩, ⟨false, 148474443321640228⟩)]⟩,
      some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 21963027857461017⟩, ⟨false, 48025591847614902⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4325208478606013⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨10421, 12288⟩, [⟨false, 11491404448442102⟩]⟩,
      some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9392467193782494⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G5B5_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G5B5_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1879797101825062468⟩, ⟨false, 1879797101825062468⟩⟩ ⟨⟨false, 18890358217103280⟩, ⟨false, 18890358217103280⟩⟩ ⟨⟨false, 147577438039237654⟩, ⟨false, 147577438039237654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G5B5.lowPanels)) (congrArg₂ List.append supCol3N5S12G5B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1879797101825062468⟩, ⟨false, 1879797101825062468⟩⟩ ⟨⟨false, 18890358217103280⟩, ⟨false, 18890358217103280⟩⟩ ⟨⟨false, 147577438039237654⟩, ⟨false, 147577438039237654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G5B5.lowPanels)) (congrArg₂ List.append supCol3N5S12G5B5_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1879797101825062468⟩, ⟨false, 1879797101825062468⟩⟩ ⟨⟨false, 18890358217103280⟩, ⟨false, 18890358217103280⟩⟩ ⟨⟨false, 147577438039237654⟩, ⟨false, 147577438039237654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G5B5.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1879797101825062468⟩, ⟨false, 1879797101825062468⟩⟩ ⟨⟨false, 18890358217103280⟩, ⟨false, 18890358217103280⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G5B5.highPanels)) (congrArg₂ List.append supCol3N5S12G5B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1879797101825062468⟩, ⟨false, 1879797101825062468⟩⟩ ⟨⟨false, 18890358217103280⟩, ⟨false, 18890358217103280⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G5B5.highPanels)) (congrArg₂ List.append supCol3N5S12G5B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1879797101825062468⟩, ⟨false, 1879797101825062468⟩⟩ ⟨⟨false, 18890358217103280⟩, ⟨false, 18890358217103280⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G5B5.highPanels)) (congrArg₂ List.append supCol3N5S12G5B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1879797101825062468⟩, ⟨false, 1879797101825062468⟩⟩ ⟨⟨false, 18890358217103280⟩, ⟨false, 18890358217103280⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G5B5.highPanels))) = []))))))))
    supCol3N5S12G5B5_fin

private theorem supCol3N5S12G5B6_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B6 =
      some (⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩, ⟨⟨false, 1869123095398526624⟩, ⟨false, 1869123095398526624⟩⟩, ⟨⟨false, 19064661630189637⟩, ⟨false, 19064661630189637⟩⟩, ⟨⟨false, 148256731285627165⟩, ⟨false, 148256731285627165⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B6_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1869123095398526624⟩, ⟨false, 1869123095398526624⟩⟩ ⟨⟨false, 19064661630189637⟩, ⟨false, 19064661630189637⟩⟩ ⟨⟨false, 148256731285627165⟩, ⟨false, 148256731285627165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G5B6.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6861, 51200⟩, [(⟨false, 3790043545749097⟩, ⟨false, 128191311303495673⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B6_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1869123095398526624⟩, ⟨false, 1869123095398526624⟩⟩ ⟨⟨false, 19064661630189637⟩, ⟨false, 19064661630189637⟩⟩ ⟨⟨false, 148256731285627165⟩, ⟨false, 148256731285627165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G5B6.lowPanels =
      [some ⟨⟨6861, 51200⟩, ⟨15677, 51200⟩, [(⟨false, 19743522908243404⟩, ⟨false, 63553228373222619⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B6_low2 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1869123095398526624⟩, ⟨false, 1869123095398526624⟩⟩ ⟨⟨false, 19064661630189637⟩, ⟨false, 19064661630189637⟩⟩ ⟨⟨false, 148256731285627165⟩, ⟨false, 148256731285627165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G5B6.lowPanels =
      [some ⟨⟨15677, 51200⟩, ⟨9, 25⟩, [(⟨false, 5131305542779955⟩, ⟨false, 4743405276682748⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B6_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1869123095398526624⟩, ⟨false, 1869123095398526624⟩⟩ ⟨⟨false, 19064661630189637⟩, ⟨false, 19064661630189637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G5B6.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 4239219936627284⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B6_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1869123095398526624⟩, ⟨false, 1869123095398526624⟩⟩ ⟨⟨false, 19064661630189637⟩, ⟨false, 19064661630189637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G5B6.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨4813, 6144⟩, [⟨false, 6220437964464992⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B6_high2 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1869123095398526624⟩, ⟨false, 1869123095398526624⟩⟩ ⟨⟨false, 19064661630189637⟩, ⟨false, 19064661630189637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G5B6.highPanels =
      [some ⟨⟨4813, 6144⟩, ⟨1023, 1024⟩, [⟨false, 14707639989138724⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G5B6_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B6 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6861, 51200⟩, [(⟨false, 3790043545749097⟩, ⟨false, 128191311303495673⟩)]⟩,
      some ⟨⟨6861, 51200⟩, ⟨15677, 51200⟩, [(⟨false, 19743522908243404⟩, ⟨false, 63553228373222619⟩)]⟩,
      some ⟨⟨15677, 51200⟩, ⟨9, 25⟩, [(⟨false, 5131305542779955⟩, ⟨false, 4743405276682748⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 4239219936627284⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨4813, 6144⟩, [⟨false, 6220437964464992⟩]⟩,
      some ⟨⟨4813, 6144⟩, ⟨1023, 1024⟩, [⟨false, 14707639989138724⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G5B6_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨597321, 640000⟩ ⟨37387, 40000⟩ supCol3N5S12G5B6 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G5B6_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1869123095398526624⟩, ⟨false, 1869123095398526624⟩⟩ ⟨⟨false, 19064661630189637⟩, ⟨false, 19064661630189637⟩⟩ ⟨⟨false, 148256731285627165⟩, ⟨false, 148256731285627165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G5B6.lowPanels)) (congrArg₂ List.append supCol3N5S12G5B6_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1869123095398526624⟩, ⟨false, 1869123095398526624⟩⟩ ⟨⟨false, 19064661630189637⟩, ⟨false, 19064661630189637⟩⟩ ⟨⟨false, 148256731285627165⟩, ⟨false, 148256731285627165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G5B6.lowPanels)) (congrArg₂ List.append supCol3N5S12G5B6_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1869123095398526624⟩, ⟨false, 1869123095398526624⟩⟩ ⟨⟨false, 19064661630189637⟩, ⟨false, 19064661630189637⟩⟩ ⟨⟨false, 148256731285627165⟩, ⟨false, 148256731285627165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G5B6.lowPanels)) (congrArg₂ List.append supCol3N5S12G5B6_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1869123095398526624⟩, ⟨false, 1869123095398526624⟩⟩ ⟨⟨false, 19064661630189637⟩, ⟨false, 19064661630189637⟩⟩ ⟨⟨false, 148256731285627165⟩, ⟨false, 148256731285627165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G5B6.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1869123095398526624⟩, ⟨false, 1869123095398526624⟩⟩ ⟨⟨false, 19064661630189637⟩, ⟨false, 19064661630189637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G5B6.highPanels)) (congrArg₂ List.append supCol3N5S12G5B6_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1869123095398526624⟩, ⟨false, 1869123095398526624⟩⟩ ⟨⟨false, 19064661630189637⟩, ⟨false, 19064661630189637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G5B6.highPanels)) (congrArg₂ List.append supCol3N5S12G5B6_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1869123095398526624⟩, ⟨false, 1869123095398526624⟩⟩ ⟨⟨false, 19064661630189637⟩, ⟨false, 19064661630189637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G5B6.highPanels)) (congrArg₂ List.append supCol3N5S12G5B6_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G5B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1869123095398526624⟩, ⟨false, 1869123095398526624⟩⟩ ⟨⟨false, 19064661630189637⟩, ⟨false, 19064661630189637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G5B6.highPanels))) = []))))))))
    supCol3N5S12G5B6_fin

private theorem supCol3N5S12G5_ok :
    checkSupportHGroupSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ supCol3N5S12G5 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S12G5_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S12G5B0, supCol3N5S12G5B1, supCol3N5S12G5B2, supCol3N5S12G5B3, supCol3N5S12G5B4, supCol3N5S12G5B5, supCol3N5S12G5B6] at hsc
  cases hsc with
  | head => exact supCol3N5S12G5B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S12G5B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S12G5B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S12G5B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S12G5B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S12G5B5_ok
            | tail _ hsc =>
              cases hsc with
              | head => exact supCol3N5S12G5B6_ok
              | tail _ hsc =>
                nomatch hsc

private theorem supCol3N5S12G6_head :
    checkSupportHGroupHeader ⟨155, 128⟩ supCol3N5S12G6 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G6B0_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B0 =
      some (⟨⟨false, 2447419444778680880⟩, ⟨false, 2447419444778680880⟩⟩, ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩, ⟨⟨false, 13369882088297708⟩, ⟨false, 13369882088297708⟩⟩, ⟨⟨false, 124154841120498910⟩, ⟨false, 124154841120498910⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B0_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B0.c
      ⟨⟨false, 2447419444778680880⟩, ⟨false, 2447419444778680880⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 13369882088297708⟩, ⟨false, 13369882088297708⟩⟩ ⟨⟨false, 124154841120498910⟩, ⟨false, 124154841120498910⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G6B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 28530644736576258⟩, ⟨false, 191545897813061917⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B0_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B0.c
      ⟨⟨false, 2447419444778680880⟩, ⟨false, 2447419444778680880⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 13369882088297708⟩, ⟨false, 13369882088297708⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G6B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨1429, 1792⟩, [⟨false, 14576036279215622⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B0_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B0.c
      ⟨⟨false, 2447419444778680880⟩, ⟨false, 2447419444778680880⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 13369882088297708⟩, ⟨false, 13369882088297708⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G6B0.highPanels =
      [some ⟨⟨1429, 1792⟩, ⟨1023, 1024⟩, [⟨false, 15457450301163243⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 28530644736576258⟩, ⟨false, 191545897813061917⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨1429, 1792⟩, [⟨false, 14576036279215622⟩]⟩,
      some ⟨⟨1429, 1792⟩, ⟨1023, 1024⟩, [⟨false, 15457450301163243⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G6B0_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G6B0_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B0.c ⟨⟨false, 2447419444778680880⟩, ⟨false, 2447419444778680880⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 13369882088297708⟩, ⟨false, 13369882088297708⟩⟩ ⟨⟨false, 124154841120498910⟩, ⟨false, 124154841120498910⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G6B0.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B0.c ⟨⟨false, 2447419444778680880⟩, ⟨false, 2447419444778680880⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 13369882088297708⟩, ⟨false, 13369882088297708⟩⟩ ⟨⟨false, 124154841120498910⟩, ⟨false, 124154841120498910⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S12G6B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B0.c ⟨⟨false, 2447419444778680880⟩, ⟨false, 2447419444778680880⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 13369882088297708⟩, ⟨false, 13369882088297708⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G6B0.highPanels)) (congrArg₂ List.append supCol3N5S12G6B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B0.c ⟨⟨false, 2447419444778680880⟩, ⟨false, 2447419444778680880⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 13369882088297708⟩, ⟨false, 13369882088297708⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G6B0.highPanels)) (congrArg₂ List.append supCol3N5S12G6B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B0.c ⟨⟨false, 2447419444778680880⟩, ⟨false, 2447419444778680880⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 13369882088297708⟩, ⟨false, 13369882088297708⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G6B0.highPanels))) = []))))))
    supCol3N5S12G6B0_fin

private theorem supCol3N5S12G6B1_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B1 =
      some (⟨⟨false, 2464731572307763912⟩, ⟨false, 2464731572307763912⟩⟩, ⟨⟨false, 2149221769530720883⟩, ⟨false, 2149221769530720883⟩⟩, ⟨⟨false, 16054044439178225⟩, ⟨false, 16054044439178225⟩⟩, ⟨⟨false, 136047980763562030⟩, ⟨false, 136047980763562030⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B1_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B1.c
      ⟨⟨false, 2464731572307763912⟩, ⟨false, 2464731572307763912⟩⟩ ⟨⟨false, 2149221769530720883⟩, ⟨false, 2149221769530720883⟩⟩ ⟨⟨false, 16054044439178225⟩, ⟨false, 16054044439178225⟩⟩ ⟨⟨false, 136047980763562030⟩, ⟨false, 136047980763562030⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G6B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 24730734312221685⟩, ⟨false, 189555593680121501⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B1_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B1.c
      ⟨⟨false, 2464731572307763912⟩, ⟨false, 2464731572307763912⟩⟩ ⟨⟨false, 2149221769530720883⟩, ⟨false, 2149221769530720883⟩⟩ ⟨⟨false, 16054044439178225⟩, ⟨false, 16054044439178225⟩⟩ ⟨⟨false, 136047980763562030⟩, ⟨false, 136047980763562030⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G6B1.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4170593851632706⟩, ⟨false, 3111053952669726⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B1_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B1.c
      ⟨⟨false, 2464731572307763912⟩, ⟨false, 2464731572307763912⟩⟩ ⟨⟨false, 2149221769530720883⟩, ⟨false, 2149221769530720883⟩⟩ ⟨⟨false, 16054044439178225⟩, ⟨false, 16054044439178225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G6B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 11029594606372744⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B1_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B1.c
      ⟨⟨false, 2464731572307763912⟩, ⟨false, 2464731572307763912⟩⟩ ⟨⟨false, 2149221769530720883⟩, ⟨false, 2149221769530720883⟩⟩ ⟨⟨false, 16054044439178225⟩, ⟨false, 16054044439178225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G6B1.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18401893081143824⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 24730734312221685⟩, ⟨false, 189555593680121501⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4170593851632706⟩, ⟨false, 3111053952669726⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 11029594606372744⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18401893081143824⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G6B1_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G6B1_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B1.c ⟨⟨false, 2464731572307763912⟩, ⟨false, 2464731572307763912⟩⟩ ⟨⟨false, 2149221769530720883⟩, ⟨false, 2149221769530720883⟩⟩ ⟨⟨false, 16054044439178225⟩, ⟨false, 16054044439178225⟩⟩ ⟨⟨false, 136047980763562030⟩, ⟨false, 136047980763562030⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G6B1.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B1.c ⟨⟨false, 2464731572307763912⟩, ⟨false, 2464731572307763912⟩⟩ ⟨⟨false, 2149221769530720883⟩, ⟨false, 2149221769530720883⟩⟩ ⟨⟨false, 16054044439178225⟩, ⟨false, 16054044439178225⟩⟩ ⟨⟨false, 136047980763562030⟩, ⟨false, 136047980763562030⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G6B1.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B1.c ⟨⟨false, 2464731572307763912⟩, ⟨false, 2464731572307763912⟩⟩ ⟨⟨false, 2149221769530720883⟩, ⟨false, 2149221769530720883⟩⟩ ⟨⟨false, 16054044439178225⟩, ⟨false, 16054044439178225⟩⟩ ⟨⟨false, 136047980763562030⟩, ⟨false, 136047980763562030⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G6B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B1.c ⟨⟨false, 2464731572307763912⟩, ⟨false, 2464731572307763912⟩⟩ ⟨⟨false, 2149221769530720883⟩, ⟨false, 2149221769530720883⟩⟩ ⟨⟨false, 16054044439178225⟩, ⟨false, 16054044439178225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G6B1.highPanels)) (congrArg₂ List.append supCol3N5S12G6B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B1.c ⟨⟨false, 2464731572307763912⟩, ⟨false, 2464731572307763912⟩⟩ ⟨⟨false, 2149221769530720883⟩, ⟨false, 2149221769530720883⟩⟩ ⟨⟨false, 16054044439178225⟩, ⟨false, 16054044439178225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G6B1.highPanels)) (congrArg₂ List.append supCol3N5S12G6B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B1.c ⟨⟨false, 2464731572307763912⟩, ⟨false, 2464731572307763912⟩⟩ ⟨⟨false, 2149221769530720883⟩, ⟨false, 2149221769530720883⟩⟩ ⟨⟨false, 16054044439178225⟩, ⟨false, 16054044439178225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G6B1.highPanels))) = []))))))
    supCol3N5S12G6B1_fin

private theorem supCol3N5S12G6B2_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B2 =
      some (⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩, ⟨⟨false, 2074784561773525222⟩, ⟨false, 2074784561773525222⟩⟩, ⟨⟨false, 17738823125781103⟩, ⟨false, 17738823125781103⟩⟩, ⟨⟨false, 143008638368912113⟩, ⟨false, 143008638368912113⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B2_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B2.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2074784561773525222⟩, ⟨false, 2074784561773525222⟩⟩ ⟨⟨false, 17738823125781103⟩, ⟨false, 17738823125781103⟩⟩ ⟨⟨false, 143008638368912113⟩, ⟨false, 143008638368912113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G6B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17521255649303912⟩, ⟨false, 183683228272943116⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B2_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B2.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2074784561773525222⟩, ⟨false, 2074784561773525222⟩⟩ ⟨⟨false, 17738823125781103⟩, ⟨false, 17738823125781103⟩⟩ ⟨⟨false, 143008638368912113⟩, ⟨false, 143008638368912113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G6B2.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11319298768250465⟩, ⟨false, 13390407560756514⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B2_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B2.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2074784561773525222⟩, ⟨false, 2074784561773525222⟩⟩ ⟨⟨false, 17738823125781103⟩, ⟨false, 17738823125781103⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G6B2.highPanels =
      [some ⟨⟨37, 100⟩, ⟨21, 32⟩, [⟨false, 4786037479039265⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B2_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B2.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2074784561773525222⟩, ⟨false, 2074784561773525222⟩⟩ ⟨⟨false, 17738823125781103⟩, ⟨false, 17738823125781103⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G6B2.highPanels =
      [some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 20230224878994485⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17521255649303912⟩, ⟨false, 183683228272943116⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11319298768250465⟩, ⟨false, 13390407560756514⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨21, 32⟩, [⟨false, 4786037479039265⟩]⟩,
      some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 20230224878994485⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G6B2_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G6B2_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B2.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2074784561773525222⟩, ⟨false, 2074784561773525222⟩⟩ ⟨⟨false, 17738823125781103⟩, ⟨false, 17738823125781103⟩⟩ ⟨⟨false, 143008638368912113⟩, ⟨false, 143008638368912113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G6B2.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B2.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2074784561773525222⟩, ⟨false, 2074784561773525222⟩⟩ ⟨⟨false, 17738823125781103⟩, ⟨false, 17738823125781103⟩⟩ ⟨⟨false, 143008638368912113⟩, ⟨false, 143008638368912113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G6B2.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B2.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2074784561773525222⟩, ⟨false, 2074784561773525222⟩⟩ ⟨⟨false, 17738823125781103⟩, ⟨false, 17738823125781103⟩⟩ ⟨⟨false, 143008638368912113⟩, ⟨false, 143008638368912113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G6B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B2.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2074784561773525222⟩, ⟨false, 2074784561773525222⟩⟩ ⟨⟨false, 17738823125781103⟩, ⟨false, 17738823125781103⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G6B2.highPanels)) (congrArg₂ List.append supCol3N5S12G6B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B2.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2074784561773525222⟩, ⟨false, 2074784561773525222⟩⟩ ⟨⟨false, 17738823125781103⟩, ⟨false, 17738823125781103⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G6B2.highPanels)) (congrArg₂ List.append supCol3N5S12G6B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B2.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2074784561773525222⟩, ⟨false, 2074784561773525222⟩⟩ ⟨⟨false, 17738823125781103⟩, ⟨false, 17738823125781103⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G6B2.highPanels))) = []))))))
    supCol3N5S12G6B2_fin

private theorem supCol3N5S12G6B3_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B3 =
      some (⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩, ⟨⟨false, 2001821181161629287⟩, ⟨false, 2001821181161629287⟩⟩, ⟨⟨false, 18657903059013046⟩, ⟨false, 18657903059013046⟩⟩, ⟨⟨false, 146666620836528493⟩, ⟨false, 146666620836528493⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B3_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B3.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2001821181161629287⟩, ⟨false, 2001821181161629287⟩⟩ ⟨⟨false, 18657903059013046⟩, ⟨false, 18657903059013046⟩⟩ ⟨⟨false, 146666620836528493⟩, ⟨false, 146666620836528493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G6B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4369, 25600⟩, [(⟨false, 7059179260884764⟩, ⟨false, 150870683569751392⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B3_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B3.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2001821181161629287⟩, ⟨false, 2001821181161629287⟩⟩ ⟨⟨false, 18657903059013046⟩, ⟨false, 18657903059013046⟩⟩ ⟨⟨false, 146666620836528493⟩, ⟨false, 146666620836528493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G6B3.lowPanels =
      [some ⟨⟨4369, 25600⟩, ⟨37, 100⟩, [(⟨false, 22191128234688390⟩, ⟨false, 46166011298010349⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B3_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B3.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2001821181161629287⟩, ⟨false, 2001821181161629287⟩⟩ ⟨⟨false, 18657903059013046⟩, ⟨false, 18657903059013046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G6B3.highPanels =
      [some ⟨⟨37, 100⟩, ⟨1463, 2400⟩, [⟨false, 3891418724121254⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B3_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B3.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2001821181161629287⟩, ⟨false, 2001821181161629287⟩⟩ ⟨⟨false, 18657903059013046⟩, ⟨false, 18657903059013046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G6B3.highPanels =
      [some ⟨⟨1463, 2400⟩, ⟨431, 448⟩, [⟨false, 20072870224890650⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B3_high2 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B3.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2001821181161629287⟩, ⟨false, 2001821181161629287⟩⟩ ⟨⟨false, 18657903059013046⟩, ⟨false, 18657903059013046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G6B3.highPanels =
      [some ⟨⟨431, 448⟩, ⟨1023, 1024⟩, [⟨false, 792023976789018⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4369, 25600⟩, [(⟨false, 7059179260884764⟩, ⟨false, 150870683569751392⟩)]⟩,
      some ⟨⟨4369, 25600⟩, ⟨37, 100⟩, [(⟨false, 22191128234688390⟩, ⟨false, 46166011298010349⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨1463, 2400⟩, [⟨false, 3891418724121254⟩]⟩,
      some ⟨⟨1463, 2400⟩, ⟨431, 448⟩, [⟨false, 20072870224890650⟩]⟩,
      some ⟨⟨431, 448⟩, ⟨1023, 1024⟩, [⟨false, 792023976789018⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G6B3_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G6B3_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B3.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2001821181161629287⟩, ⟨false, 2001821181161629287⟩⟩ ⟨⟨false, 18657903059013046⟩, ⟨false, 18657903059013046⟩⟩ ⟨⟨false, 146666620836528493⟩, ⟨false, 146666620836528493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G6B3.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B3.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2001821181161629287⟩, ⟨false, 2001821181161629287⟩⟩ ⟨⟨false, 18657903059013046⟩, ⟨false, 18657903059013046⟩⟩ ⟨⟨false, 146666620836528493⟩, ⟨false, 146666620836528493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G6B3.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B3.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2001821181161629287⟩, ⟨false, 2001821181161629287⟩⟩ ⟨⟨false, 18657903059013046⟩, ⟨false, 18657903059013046⟩⟩ ⟨⟨false, 146666620836528493⟩, ⟨false, 146666620836528493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G6B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B3.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2001821181161629287⟩, ⟨false, 2001821181161629287⟩⟩ ⟨⟨false, 18657903059013046⟩, ⟨false, 18657903059013046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G6B3.highPanels)) (congrArg₂ List.append supCol3N5S12G6B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B3.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2001821181161629287⟩, ⟨false, 2001821181161629287⟩⟩ ⟨⟨false, 18657903059013046⟩, ⟨false, 18657903059013046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G6B3.highPanels)) (congrArg₂ List.append supCol3N5S12G6B3_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B3.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2001821181161629287⟩, ⟨false, 2001821181161629287⟩⟩ ⟨⟨false, 18657903059013046⟩, ⟨false, 18657903059013046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G6B3.highPanels)) (congrArg₂ List.append supCol3N5S12G6B3_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B3.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2001821181161629287⟩, ⟨false, 2001821181161629287⟩⟩ ⟨⟨false, 18657903059013046⟩, ⟨false, 18657903059013046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G6B3.highPanels))) = []))))))))
    supCol3N5S12G6B3_fin

private theorem supCol3N5S12G6B4_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B4 =
      some (⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩, ⟨⟨false, 1948160863184752037⟩, ⟨false, 1948160863184752037⟩⟩, ⟨⟨false, 18895162875784339⟩, ⟨false, 18895162875784339⟩⟩, ⟨⟨false, 147596204600730563⟩, ⟨false, 147596204600730563⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B4_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B4.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1948160863184752037⟩, ⟨false, 1948160863184752037⟩⟩ ⟨⟨false, 18895162875784339⟩, ⟨false, 18895162875784339⟩⟩ ⟨⟨false, 147596204600730563⟩, ⟨false, 147596204600730563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G6B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4638726032980138⟩, ⟨false, 135468563796698126⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B4_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B4.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1948160863184752037⟩, ⟨false, 1948160863184752037⟩⟩ ⟨⟨false, 18895162875784339⟩, ⟨false, 18895162875784339⟩⟩ ⟨⟨false, 147596204600730563⟩, ⟨false, 147596204600730563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G6B4.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 19966802934330835⟩, ⟨false, 57538743088168286⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B4_low2 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B4.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1948160863184752037⟩, ⟨false, 1948160863184752037⟩⟩ ⟨⟨false, 18895162875784339⟩, ⟨false, 18895162875784339⟩⟩ ⟨⟨false, 147596204600730563⟩, ⟨false, 147596204600730563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G6B4.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3958766422941531⟩, ⟨false, 3482256044461317⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B4_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B4.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1948160863184752037⟩, ⟨false, 1948160863184752037⟩⟩ ⟨⟨false, 18895162875784339⟩, ⟨false, 18895162875784339⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G6B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4398646111844935⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B4_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B4.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1948160863184752037⟩, ⟨false, 1948160863184752037⟩⟩ ⟨⟨false, 18895162875784339⟩, ⟨false, 18895162875784339⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G6B4.highPanels =
      [some ⟨⟨421, 700⟩, ⟨2539, 3072⟩, [⟨false, 9564136802366927⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B4_high2 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B4.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1948160863184752037⟩, ⟨false, 1948160863184752037⟩⟩ ⟨⟨false, 18895162875784339⟩, ⟨false, 18895162875784339⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G6B4.highPanels =
      [some ⟨⟨2539, 3072⟩, ⟨1023, 1024⟩, [⟨false, 11300944314119260⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4638726032980138⟩, ⟨false, 135468563796698126⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 19966802934330835⟩, ⟨false, 57538743088168286⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3958766422941531⟩, ⟨false, 3482256044461317⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4398646111844935⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨2539, 3072⟩, [⟨false, 9564136802366927⟩]⟩,
      some ⟨⟨2539, 3072⟩, ⟨1023, 1024⟩, [⟨false, 11300944314119260⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G6B4_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G6B4_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B4.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1948160863184752037⟩, ⟨false, 1948160863184752037⟩⟩ ⟨⟨false, 18895162875784339⟩, ⟨false, 18895162875784339⟩⟩ ⟨⟨false, 147596204600730563⟩, ⟨false, 147596204600730563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G6B4.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B4.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1948160863184752037⟩, ⟨false, 1948160863184752037⟩⟩ ⟨⟨false, 18895162875784339⟩, ⟨false, 18895162875784339⟩⟩ ⟨⟨false, 147596204600730563⟩, ⟨false, 147596204600730563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G6B4.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B4.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1948160863184752037⟩, ⟨false, 1948160863184752037⟩⟩ ⟨⟨false, 18895162875784339⟩, ⟨false, 18895162875784339⟩⟩ ⟨⟨false, 147596204600730563⟩, ⟨false, 147596204600730563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G6B4.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B4.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1948160863184752037⟩, ⟨false, 1948160863184752037⟩⟩ ⟨⟨false, 18895162875784339⟩, ⟨false, 18895162875784339⟩⟩ ⟨⟨false, 147596204600730563⟩, ⟨false, 147596204600730563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G6B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B4.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1948160863184752037⟩, ⟨false, 1948160863184752037⟩⟩ ⟨⟨false, 18895162875784339⟩, ⟨false, 18895162875784339⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G6B4.highPanels)) (congrArg₂ List.append supCol3N5S12G6B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B4.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1948160863184752037⟩, ⟨false, 1948160863184752037⟩⟩ ⟨⟨false, 18895162875784339⟩, ⟨false, 18895162875784339⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G6B4.highPanels)) (congrArg₂ List.append supCol3N5S12G6B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B4.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1948160863184752037⟩, ⟨false, 1948160863184752037⟩⟩ ⟨⟨false, 18895162875784339⟩, ⟨false, 18895162875784339⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G6B4.highPanels)) (congrArg₂ List.append supCol3N5S12G6B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B4.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1948160863184752037⟩, ⟨false, 1948160863184752037⟩⟩ ⟨⟨false, 18895162875784339⟩, ⟨false, 18895162875784339⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G6B4.highPanels))) = []))))))))
    supCol3N5S12G6B4_fin

private theorem supCol3N5S12G6B5_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B5 =
      some (⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩, ⟨⟨false, 1938991710563329666⟩, ⟨false, 1938991710563329666⟩⟩, ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩, ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B5_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1938991710563329666⟩, ⟨false, 1938991710563329666⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G6B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6861, 51200⟩, [(⟨false, 3782105176083549⟩, ⟨false, 128191311303495673⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B5_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1938991710563329666⟩, ⟨false, 1938991710563329666⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G6B5.lowPanels =
      [some ⟨⟨6861, 51200⟩, ⟨15677, 51200⟩, [(⟨false, 19705025321409913⟩, ⟨false, 63553228373222619⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B5_low2 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1938991710563329666⟩, ⟨false, 1938991710563329666⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G6B5.lowPanels =
      [some ⟨⟨15677, 51200⟩, ⟨9, 25⟩, [(⟨false, 5128966451017883⟩, ⟨false, 4743405276682748⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B5_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1938991710563329666⟩, ⟨false, 1938991710563329666⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G6B5.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 4293997757777868⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B5_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1938991710563329666⟩, ⟨false, 1938991710563329666⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G6B5.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨4813, 6144⟩, [⟨false, 6220437964464992⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B5_high2 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B5.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1938991710563329666⟩, ⟨false, 1938991710563329666⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G6B5.highPanels =
      [some ⟨⟨4813, 6144⟩, ⟨1023, 1024⟩, [⟨false, 14707639989138724⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6861, 51200⟩, [(⟨false, 3782105176083549⟩, ⟨false, 128191311303495673⟩)]⟩,
      some ⟨⟨6861, 51200⟩, ⟨15677, 51200⟩, [(⟨false, 19705025321409913⟩, ⟨false, 63553228373222619⟩)]⟩,
      some ⟨⟨15677, 51200⟩, ⟨9, 25⟩, [(⟨false, 5128966451017883⟩, ⟨false, 4743405276682748⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 4293997757777868⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨4813, 6144⟩, [⟨false, 6220437964464992⟩]⟩,
      some ⟨⟨4813, 6144⟩, ⟨1023, 1024⟩, [⟨false, 14707639989138724⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G6B5_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G6B5_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1938991710563329666⟩, ⟨false, 1938991710563329666⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G6B5.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1938991710563329666⟩, ⟨false, 1938991710563329666⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G6B5.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B5_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1938991710563329666⟩, ⟨false, 1938991710563329666⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G6B5.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1938991710563329666⟩, ⟨false, 1938991710563329666⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G6B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1938991710563329666⟩, ⟨false, 1938991710563329666⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G6B5.highPanels)) (congrArg₂ List.append supCol3N5S12G6B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1938991710563329666⟩, ⟨false, 1938991710563329666⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G6B5.highPanels)) (congrArg₂ List.append supCol3N5S12G6B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1938991710563329666⟩, ⟨false, 1938991710563329666⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G6B5.highPanels)) (congrArg₂ List.append supCol3N5S12G6B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B5.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1938991710563329666⟩, ⟨false, 1938991710563329666⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G6B5.highPanels))) = []))))))))
    supCol3N5S12G6B5_fin

private theorem supCol3N5S12G6B6_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B6 =
      some (⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩, ⟨⟨false, 1936875105781988481⟩, ⟨false, 1936875105781988481⟩⟩, ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩, ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B6_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1936875105781988481⟩, ⟨false, 1936875105781988481⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G6B6.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6861, 51200⟩, [(⟨false, 3782105175941616⟩, ⟨false, 128191311303495673⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B6_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1936875105781988481⟩, ⟨false, 1936875105781988481⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G6B6.lowPanels =
      [some ⟨⟨6861, 51200⟩, ⟨15677, 51200⟩, [(⟨false, 19705025321409913⟩, ⟨false, 63553228373222619⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B6_low2 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1936875105781988481⟩, ⟨false, 1936875105781988481⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G6B6.lowPanels =
      [some ⟨⟨15677, 51200⟩, ⟨9, 25⟩, [(⟨false, 5128728594447172⟩, ⟨false, 4743405276682748⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B6_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1936875105781988481⟩, ⟨false, 1936875105781988481⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G6B6.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 4293216268349705⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B6_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1936875105781988481⟩, ⟨false, 1936875105781988481⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G6B6.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨4813, 6144⟩, [⟨false, 6220437964464992⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B6_high2 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B6.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1936875105781988481⟩, ⟨false, 1936875105781988481⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S12G6B6.highPanels =
      [some ⟨⟨4813, 6144⟩, ⟨1023, 1024⟩, [⟨false, 14707639989138724⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G6B6_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B6 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6861, 51200⟩, [(⟨false, 3782105175941616⟩, ⟨false, 128191311303495673⟩)]⟩,
      some ⟨⟨6861, 51200⟩, ⟨15677, 51200⟩, [(⟨false, 19705025321409913⟩, ⟨false, 63553228373222619⟩)]⟩,
      some ⟨⟨15677, 51200⟩, ⟨9, 25⟩, [(⟨false, 5128728594447172⟩, ⟨false, 4743405276682748⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 4293216268349705⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨4813, 6144⟩, [⟨false, 6220437964464992⟩]⟩,
      some ⟨⟨4813, 6144⟩, ⟨1023, 1024⟩, [⟨false, 14707639989138724⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G6B6_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨37387, 40000⟩ ⟨15129, 16000⟩ supCol3N5S12G6B6 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G6B6_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1936875105781988481⟩, ⟨false, 1936875105781988481⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G6B6.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B6_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1936875105781988481⟩, ⟨false, 1936875105781988481⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G6B6.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B6_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1936875105781988481⟩, ⟨false, 1936875105781988481⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G6B6.lowPanels)) (congrArg₂ List.append supCol3N5S12G6B6_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1936875105781988481⟩, ⟨false, 1936875105781988481⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 147939826000170749⟩, ⟨false, 147939826000170749⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G6B6.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1936875105781988481⟩, ⟨false, 1936875105781988481⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G6B6.highPanels)) (congrArg₂ List.append supCol3N5S12G6B6_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1936875105781988481⟩, ⟨false, 1936875105781988481⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G6B6.highPanels)) (congrArg₂ List.append supCol3N5S12G6B6_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1936875105781988481⟩, ⟨false, 1936875105781988481⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S12G6B6.highPanels)) (congrArg₂ List.append supCol3N5S12G6B6_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G6B6.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 1936875105781988481⟩, ⟨false, 1936875105781988481⟩⟩ ⟨⟨false, 18983245632515214⟩, ⟨false, 18983245632515214⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S12G6B6.highPanels))) = []))))))))
    supCol3N5S12G6B6_fin

private theorem supCol3N5S12G6_ok :
    checkSupportHGroupSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ supCol3N5S12G6 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S12G6_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S12G6B0, supCol3N5S12G6B1, supCol3N5S12G6B2, supCol3N5S12G6B3, supCol3N5S12G6B4, supCol3N5S12G6B5, supCol3N5S12G6B6] at hsc
  cases hsc with
  | head => exact supCol3N5S12G6B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S12G6B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S12G6B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S12G6B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S12G6B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S12G6B5_ok
            | tail _ hsc =>
              cases hsc with
              | head => exact supCol3N5S12G6B6_ok
              | tail _ hsc =>
                nomatch hsc

private theorem supCol3N5S12G7_head :
    checkSupportHGroupHeader ⟨155, 128⟩ supCol3N5S12G7 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G7B0_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨15129, 16000⟩ ⟨19129, 20000⟩ supCol3N5S12G7B0 =
      some (⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩, ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩, ⟨⟨false, 18327646881963698⟩, ⟨false, 18327646881963698⟩⟩, ⟨⟨false, 145362781409329721⟩, ⟨false, 145362781409329721⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G7B0_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G7B0.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18327646881963698⟩, ⟨false, 18327646881963698⟩⟩ ⟨⟨false, 145362781409329721⟩, ⟨false, 145362781409329721⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G7B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5503, 25600⟩, [(⟨false, 12095312970635234⟩, ⟨false, 170733473700519289⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G7B0_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G7B0.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18327646881963698⟩, ⟨false, 18327646881963698⟩⟩ ⟨⟨false, 145362781409329721⟩, ⟨false, 145362781409329721⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G7B0.lowPanels =
      [some ⟨⟨5503, 25600⟩, ⟨37, 100⟩, [(⟨false, 17057161227014152⟩, ⟨false, 26318486426701070⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G7B0_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G7B0.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18327646881963698⟩, ⟨false, 18327646881963698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G7B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨8143, 12800⟩, [⟨false, 4244605579634897⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G7B0_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G7B0.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18327646881963698⟩, ⟨false, 18327646881963698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G7B0.highPanels =
      [some ⟨⟨8143, 12800⟩, ⟨1023, 1024⟩, [⟨false, 20561534573379115⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G7B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨15129, 16000⟩ ⟨19129, 20000⟩ supCol3N5S12G7B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5503, 25600⟩, [(⟨false, 12095312970635234⟩, ⟨false, 170733473700519289⟩)]⟩,
      some ⟨⟨5503, 25600⟩, ⟨37, 100⟩, [(⟨false, 17057161227014152⟩, ⟨false, 26318486426701070⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨8143, 12800⟩, [⟨false, 4244605579634897⟩]⟩,
      some ⟨⟨8143, 12800⟩, ⟨1023, 1024⟩, [⟨false, 20561534573379115⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G7B0_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨15129, 16000⟩ ⟨19129, 20000⟩ supCol3N5S12G7B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G7B0_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G7B0.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18327646881963698⟩, ⟨false, 18327646881963698⟩⟩ ⟨⟨false, 145362781409329721⟩, ⟨false, 145362781409329721⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G7B0.lowPanels)) (congrArg₂ List.append supCol3N5S12G7B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G7B0.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18327646881963698⟩, ⟨false, 18327646881963698⟩⟩ ⟨⟨false, 145362781409329721⟩, ⟨false, 145362781409329721⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G7B0.lowPanels)) (congrArg₂ List.append supCol3N5S12G7B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G7B0.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18327646881963698⟩, ⟨false, 18327646881963698⟩⟩ ⟨⟨false, 145362781409329721⟩, ⟨false, 145362781409329721⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G7B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G7B0.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18327646881963698⟩, ⟨false, 18327646881963698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G7B0.highPanels)) (congrArg₂ List.append supCol3N5S12G7B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G7B0.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18327646881963698⟩, ⟨false, 18327646881963698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G7B0.highPanels)) (congrArg₂ List.append supCol3N5S12G7B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G7B0.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 18327646881963698⟩, ⟨false, 18327646881963698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G7B0.highPanels))) = []))))))
    supCol3N5S12G7B0_fin

private theorem supCol3N5S12G7_ok :
    checkSupportHGroupSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ supCol3N5S12G7 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S12G7_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S12G7B0] at hsc
  cases hsc with
  | head => exact supCol3N5S12G7B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S12G8_head :
    checkSupportHGroupHeader ⟨155, 128⟩ supCol3N5S12G8 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G8B0_bds :
    computeSubcellBounds ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩ ⟨false, 2471681601925427266⟩
      ⟨19129, 20000⟩ ⟨1, 1⟩ supCol3N5S12G8B0 =
      some (⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩, ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩, ⟨⟨false, 17664455652912386⟩, ⟨false, 17664455652912386⟩⟩, ⟨⟨false, 142708551914090529⟩, ⟨false, 142708551914090529⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G8B0_low0 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G8B0.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17664455652912386⟩, ⟨false, 17664455652912386⟩⟩ ⟨⟨false, 142708551914090529⟩, ⟨false, 142708551914090529⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G8B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17486896120757766⟩, ⟨false, 183683228272943116⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G8B0_low1 :
    evalSupportLowChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G8B0.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17664455652912386⟩, ⟨false, 17664455652912386⟩⟩ ⟨⟨false, 142708551914090529⟩, ⟨false, 142708551914090529⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G8B0.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11424979066202162⟩, ⟨false, 13390488756864659⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G8B0_high0 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G8B0.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17664455652912386⟩, ⟨false, 17664455652912386⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S12G8B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨21, 32⟩, [⟨false, 4775355756326120⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G8B0_high1 :
    evalSupportHighChunk16 [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G8B0.c
      ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17664455652912386⟩, ⟨false, 17664455652912386⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S12G8B0.highPanels =
      [some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 20230224878994485⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S12G8B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨19129, 20000⟩ ⟨1, 1⟩ supCol3N5S12G8B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17486896120757766⟩, ⟨false, 183683228272943116⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11424979066202162⟩, ⟨false, 13390488756864659⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨21, 32⟩, [⟨false, 4775355756326120⟩]⟩,
      some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 20230224878994485⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S12G8B0_ok :
    checkSupportSubcellSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ ⟨19129, 20000⟩ ⟨1, 1⟩ supCol3N5S12G8B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S12G8B0_bds supCol3N5Sl12_a0_eq supCol3N5Sl12_endN_eq supCol3N5Sl12_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G8B0.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17664455652912386⟩, ⟨false, 17664455652912386⟩⟩ ⟨⟨false, 142708551914090529⟩, ⟨false, 142708551914090529⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G8B0.lowPanels)) (congrArg₂ List.append supCol3N5S12G8B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G8B0.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17664455652912386⟩, ⟨false, 17664455652912386⟩⟩ ⟨⟨false, 142708551914090529⟩, ⟨false, 142708551914090529⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G8B0.lowPanels)) (congrArg₂ List.append supCol3N5S12G8B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G8B0.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17664455652912386⟩, ⟨false, 17664455652912386⟩⟩ ⟨⟨false, 142708551914090529⟩, ⟨false, 142708551914090529⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G8B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G8B0.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17664455652912386⟩, ⟨false, 17664455652912386⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S12G8B0.highPanels)) (congrArg₂ List.append supCol3N5S12G8B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G8B0.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17664455652912386⟩, ⟨false, 17664455652912386⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S12G8B0.highPanels)) (congrArg₂ List.append supCol3N5S12G8B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ supCol3N5S12G8B0.c ⟨⟨false, 2471681601925427266⟩, ⟨false, 2471681601925427266⟩⟩ ⟨⟨false, 2169630912096836630⟩, ⟨false, 2169630912096836630⟩⟩ ⟨⟨false, 17664455652912386⟩, ⟨false, 17664455652912386⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S12G8B0.highPanels))) = []))))))
    supCol3N5S12G8B0_fin

private theorem supCol3N5S12G8_ok :
    checkSupportHGroupSpec [5] ⟨387, 320⟩ ⟨155, 128⟩ ⟨13, 5⟩ ⟨932904549, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2471681601925427266⟩ supCol3N5S12G8 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S12G8_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S12G8B0] at hsc
  cases hsc with
  | head => exact supCol3N5S12G8B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip12_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip12 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip12_head supCol3N5Strip12_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S12G0, supCol3N5S12G1, supCol3N5S12G2, supCol3N5S12G3, supCol3N5S12G4, supCol3N5S12G5, supCol3N5S12G6, supCol3N5S12G7, supCol3N5S12G8] at hgrp
  cases hgrp with
  | head => exact supCol3N5S12G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S12G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S12G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N5S12G3_ok
        | tail _ hgrp =>
          cases hgrp with
          | head => exact supCol3N5S12G4_ok
          | tail _ hgrp =>
            cases hgrp with
            | head => exact supCol3N5S12G5_ok
            | tail _ hgrp =>
              cases hgrp with
              | head => exact supCol3N5S12G6_ok
              | tail _ hgrp =>
                cases hgrp with
                | head => exact supCol3N5S12G7_ok
                | tail _ hgrp =>
                  cases hgrp with
                  | head => exact supCol3N5S12G8_ok
                  | tail _ hgrp =>
                    nomatch hgrp

end BerryEsseen
