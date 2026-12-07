module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN5To9DData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `8 ≤ n ≤ 9` on `[71/20, 19/5]` (`R = 7`) — Kernel Verification

Verifies all subcells, `h`-groups, `ρ`-strips, and full cover via modular 16-panel
C++ kernel definitional reduction (`prawitz_kernel_eq_rfl` / `prawitz_kernel_rfl`).
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN5To9D_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9D_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9D_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9DStrip00_dbase :
    computeStripDBaseHi supTailN5To9DStrip00.rhoLo supTailN5To9DStrip00.rhoHi supTailN5To9DStrip00.R
      supTailN5To9DStrip00.bRhoHiHi supTailN5To9DStrip00.bRhoLoHi supTailN5To9DStrip00.sRhoLo = some ⟨false, 5200602580472997832⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9DStrip00_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9DStrip00 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9DS00G0_head :
    checkSupportHGroupHeader ⟨19, 5⟩ supTailN5To9DS00G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9DS00G0B0_bds :
    computeSubcellBounds ⟨71, 20⟩ ⟨19, 5⟩ ⟨7, 1⟩ ⟨29283991, 62500000⟩ ⟨false, 5200602580472997832⟩
      ⟨5263, 20000⟩ ⟨1, 1⟩ supTailN5To9DS00G0B0 =
      some (⟨⟨false, 5200602580472997832⟩, ⟨false, 5200602580472997832⟩⟩, ⟨⟨false, 28700059321346444213⟩, ⟨false, 28700059321346444213⟩⟩, ⟨⟨false, 455418939224984969⟩, ⟨false, 455418939224984969⟩⟩, ⟨⟨false, 724611819278242157⟩, ⟨false, 724611819278242157⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9DS00G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨71, 20⟩ ⟨19, 5⟩ ⟨7, 1⟩ supTailN5To9DS00G0B0.c
      ⟨⟨false, 5200602580472997832⟩, ⟨false, 5200602580472997832⟩⟩ ⟨⟨false, 28700059321346444213⟩, ⟨false, 28700059321346444213⟩⟩ ⟨⟨false, 455418939224984969⟩, ⟨false, 455418939224984969⟩⟩ ⟨⟨false, 724611819278242157⟩, ⟨false, 724611819278242157⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9DS00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 20⟩, [(⟨false, 91203884408804645⟩, ⟨false, 297160378928094573⟩), (⟨false, 95914327941877126⟩, ⟨false, 287352947186504289⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9DS00G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨71, 20⟩ ⟨19, 5⟩ ⟨7, 1⟩ supTailN5To9DS00G0B0.c
      ⟨⟨false, 5200602580472997832⟩, ⟨false, 5200602580472997832⟩⟩ ⟨⟨false, 28700059321346444213⟩, ⟨false, 28700059321346444213⟩⟩ ⟨⟨false, 455418939224984969⟩, ⟨false, 455418939224984969⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9DS00G0B0.highPanels =
      [some ⟨⟨9, 20⟩, ⟨7915, 9216⟩, [⟨false, 89852373664354119⟩, ⟨false, 82424482292186396⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9DS00G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨71, 20⟩ ⟨19, 5⟩ ⟨7, 1⟩ supTailN5To9DS00G0B0.c
      ⟨⟨false, 5200602580472997832⟩, ⟨false, 5200602580472997832⟩⟩ ⟨⟨false, 28700059321346444213⟩, ⟨false, 28700059321346444213⟩⟩ ⟨⟨false, 455418939224984969⟩, ⟨false, 455418939224984969⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN5To9DS00G0B0.highPanels =
      [some ⟨⟨7915, 9216⟩, ⟨1023, 1024⟩, [⟨false, 9692393500861946⟩, ⟨false, 9484861698304375⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9DS00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨71, 20⟩ ⟨19, 5⟩ ⟨7, 1⟩ ⟨29283991, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5263, 20000⟩ ⟨1, 1⟩ supTailN5To9DS00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 20⟩, [(⟨false, 91203884408804645⟩, ⟨false, 297160378928094573⟩), (⟨false, 95914327941877126⟩, ⟨false, 287352947186504289⟩)]⟩]
      [some ⟨⟨9, 20⟩, ⟨7915, 9216⟩, [⟨false, 89852373664354119⟩, ⟨false, 82424482292186396⟩]⟩,
      some ⟨⟨7915, 9216⟩, ⟨1023, 1024⟩, [⟨false, 9692393500861946⟩, ⟨false, 9484861698304375⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9DS00G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨71, 20⟩ ⟨19, 5⟩ ⟨7, 1⟩ ⟨29283991, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5200602580472997832⟩ ⟨5263, 20000⟩ ⟨1, 1⟩ supTailN5To9DS00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN5To9DS00G0B0_bds supTailN5To9D_a0_eq supTailN5To9D_endN_eq supTailN5To9D_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨71, 20⟩ ⟨19, 5⟩ ⟨7, 1⟩ supTailN5To9DS00G0B0.c ⟨⟨false, 5200602580472997832⟩, ⟨false, 5200602580472997832⟩⟩ ⟨⟨false, 28700059321346444213⟩, ⟨false, 28700059321346444213⟩⟩ ⟨⟨false, 455418939224984969⟩, ⟨false, 455418939224984969⟩⟩ ⟨⟨false, 724611819278242157⟩, ⟨false, 724611819278242157⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9DS00G0B0.lowPanels)) (congrArg₂ List.append supTailN5To9DS00G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨71, 20⟩ ⟨19, 5⟩ ⟨7, 1⟩ supTailN5To9DS00G0B0.c ⟨⟨false, 5200602580472997832⟩, ⟨false, 5200602580472997832⟩⟩ ⟨⟨false, 28700059321346444213⟩, ⟨false, 28700059321346444213⟩⟩ ⟨⟨false, 455418939224984969⟩, ⟨false, 455418939224984969⟩⟩ ⟨⟨false, 724611819278242157⟩, ⟨false, 724611819278242157⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN5To9DS00G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨71, 20⟩ ⟨19, 5⟩ ⟨7, 1⟩ supTailN5To9DS00G0B0.c ⟨⟨false, 5200602580472997832⟩, ⟨false, 5200602580472997832⟩⟩ ⟨⟨false, 28700059321346444213⟩, ⟨false, 28700059321346444213⟩⟩ ⟨⟨false, 455418939224984969⟩, ⟨false, 455418939224984969⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9DS00G0B0.highPanels)) (congrArg₂ List.append supTailN5To9DS00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨71, 20⟩ ⟨19, 5⟩ ⟨7, 1⟩ supTailN5To9DS00G0B0.c ⟨⟨false, 5200602580472997832⟩, ⟨false, 5200602580472997832⟩⟩ ⟨⟨false, 28700059321346444213⟩, ⟨false, 28700059321346444213⟩⟩ ⟨⟨false, 455418939224984969⟩, ⟨false, 455418939224984969⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN5To9DS00G0B0.highPanels)) (congrArg₂ List.append supTailN5To9DS00G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨71, 20⟩ ⟨19, 5⟩ ⟨7, 1⟩ supTailN5To9DS00G0B0.c ⟨⟨false, 5200602580472997832⟩, ⟨false, 5200602580472997832⟩⟩ ⟨⟨false, 28700059321346444213⟩, ⟨false, 28700059321346444213⟩⟩ ⟨⟨false, 455418939224984969⟩, ⟨false, 455418939224984969⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN5To9DS00G0B0.highPanels))) = []))))))
    supTailN5To9DS00G0B0_fin

private theorem supTailN5To9DS00G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨71, 20⟩ ⟨19, 5⟩ ⟨7, 1⟩ ⟨29283991, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5200602580472997832⟩ supTailN5To9DS00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN5To9DS00G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN5To9DS00G0B0] at hsc
  cases hsc with
  | head => exact supTailN5To9DS00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN5To9DStrip00_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9DStrip00 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN5To9DStrip00_head supTailN5To9DStrip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN5To9DS00G0] at hgrp
  cases hgrp with
  | head => exact supTailN5To9DS00G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN5To9DCover_head :
    checkSupportCoverHeader supTailN5To9DCover = true := by
  prawitz_kernel_rfl

theorem supTailN5To9DCover_ok :
    checkSupportCoverSpec supTailN5To9DCover = true := by
  refine checkSupportCoverSpec_of_strips supTailN5To9DCover_head ?_
  intro strip hstrip
  change strip ∈ [supTailN5To9DStrip00] at hstrip
  cases hstrip with
  | head => exact supTailN5To9DStrip00_ok
  | tail _ hstrip =>
    nomatch hstrip

end BerryEsseen
