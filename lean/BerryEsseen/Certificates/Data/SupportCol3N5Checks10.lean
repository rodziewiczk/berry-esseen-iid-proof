module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 10)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl10_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl10_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl10_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip10_dbase :
    computeStripDBaseHi supCol3N5Strip10.rhoLo supCol3N5Strip10.rhoHi supCol3N5Strip10.R
      supCol3N5Strip10.bRhoHiHi supCol3N5Strip10.bRhoLoHi supCol3N5Strip10.sRhoLo = some ⟨false, 2469799202773504070⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip10_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip10 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S10G0_head :
    checkSupportHGroupHeader ⟨1547, 1280⟩ supCol3N5S10G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S10G0B0_bds :
    computeSubcellBounds ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ ⟨466807789, 500000000⟩ ⟨false, 2469799202773504070⟩
      ⟨4137, 5000⟩ ⟨1, 1⟩ supCol3N5S10G0B0 =
      some (⟨⟨false, 2469799202773504070⟩, ⟨false, 2469799202773504070⟩⟩, ⟨⟨false, 2158334140902503415⟩, ⟨false, 2158334140902503415⟩⟩, ⟨⟨false, 18865024157463535⟩, ⟨false, 18865024157463535⟩⟩, ⟨⟨false, 147478446005059921⟩, ⟨false, 147478446005059921⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S10G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ supCol3N5S10G0B0.c
      ⟨⟨false, 2469799202773504070⟩, ⟨false, 2469799202773504070⟩⟩ ⟨⟨false, 2158334140902503415⟩, ⟨false, 2158334140902503415⟩⟩ ⟨⟨false, 18865024157463535⟩, ⟨false, 18865024157463535⟩⟩ ⟨⟨false, 147478446005059921⟩, ⟨false, 147478446005059921⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S10G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 7093505087810378⟩, ⟨false, 147259447956021705⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S10G0B0_low1 :
    evalSupportLowChunk16 [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ supCol3N5S10G0B0.c
      ⟨⟨false, 2469799202773504070⟩, ⟨false, 2469799202773504070⟩⟩ ⟨⟨false, 2158334140902503415⟩, ⟨false, 2158334140902503415⟩⟩ ⟨⟨false, 18865024157463535⟩, ⟨false, 18865024157463535⟩⟩ ⟨⟨false, 147478446005059921⟩, ⟨false, 147478446005059921⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S10G0B0.lowPanels =
      [some ⟨⟨4257, 25600⟩, ⟨36313, 102400⟩, [(⟨false, 21860732102889780⟩, ⟨false, 44953141926234012⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S10G0B0_low2 :
    evalSupportLowChunk16 [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ supCol3N5S10G0B0.c
      ⟨⟨false, 2469799202773504070⟩, ⟨false, 2469799202773504070⟩⟩ ⟨⟨false, 2158334140902503415⟩, ⟨false, 2158334140902503415⟩⟩ ⟨⟨false, 18865024157463535⟩, ⟨false, 18865024157463535⟩⟩ ⟨⟨false, 147478446005059921⟩, ⟨false, 147478446005059921⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S10G0B0.lowPanels =
      [some ⟨⟨36313, 102400⟩, ⟨9, 25⟩, [(⟨false, 413804964172501⟩, ⟨false, 280911582160050⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S10G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ supCol3N5S10G0B0.c
      ⟨⟨false, 2469799202773504070⟩, ⟨false, 2469799202773504070⟩⟩ ⟨⟨false, 2158334140902503415⟩, ⟨false, 2158334140902503415⟩⟩ ⟨⟨false, 18865024157463535⟩, ⟨false, 18865024157463535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S10G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4030016777952548⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S10G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ supCol3N5S10G0B0.c
      ⟨⟨false, 2469799202773504070⟩, ⟨false, 2469799202773504070⟩⟩ ⟨⟨false, 2158334140902503415⟩, ⟨false, 2158334140902503415⟩⟩ ⟨⟨false, 18865024157463535⟩, ⟨false, 18865024157463535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S10G0B0.highPanels =
      [some ⟨⟨421, 700⟩, ⟨3439, 3584⟩, [⟨false, 23855973234551058⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S10G0B0_high2 :
    evalSupportHighChunk16 [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ supCol3N5S10G0B0.c
      ⟨⟨false, 2469799202773504070⟩, ⟨false, 2469799202773504070⟩⟩ ⟨⟨false, 2158334140902503415⟩, ⟨false, 2158334140902503415⟩⟩ ⟨⟨false, 18865024157463535⟩, ⟨false, 18865024157463535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S10G0B0.highPanels =
      [some ⟨⟨3439, 3584⟩, ⟨1023, 1024⟩, [⟨false, 932198999929092⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S10G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ ⟨466807789, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨4137, 5000⟩ ⟨1, 1⟩ supCol3N5S10G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 7093505087810378⟩, ⟨false, 147259447956021705⟩)]⟩,
      some ⟨⟨4257, 25600⟩, ⟨36313, 102400⟩, [(⟨false, 21860732102889780⟩, ⟨false, 44953141926234012⟩)]⟩,
      some ⟨⟨36313, 102400⟩, ⟨9, 25⟩, [(⟨false, 413804964172501⟩, ⟨false, 280911582160050⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4030016777952548⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨3439, 3584⟩, [⟨false, 23855973234551058⟩]⟩,
      some ⟨⟨3439, 3584⟩, ⟨1023, 1024⟩, [⟨false, 932198999929092⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S10G0B0_ok :
    checkSupportSubcellSpec [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ ⟨466807789, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469799202773504070⟩ ⟨4137, 5000⟩ ⟨1, 1⟩ supCol3N5S10G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S10G0B0_bds supCol3N5Sl10_a0_eq supCol3N5Sl10_endN_eq supCol3N5Sl10_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ supCol3N5S10G0B0.c ⟨⟨false, 2469799202773504070⟩, ⟨false, 2469799202773504070⟩⟩ ⟨⟨false, 2158334140902503415⟩, ⟨false, 2158334140902503415⟩⟩ ⟨⟨false, 18865024157463535⟩, ⟨false, 18865024157463535⟩⟩ ⟨⟨false, 147478446005059921⟩, ⟨false, 147478446005059921⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S10G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S10G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ supCol3N5S10G0B0.c ⟨⟨false, 2469799202773504070⟩, ⟨false, 2469799202773504070⟩⟩ ⟨⟨false, 2158334140902503415⟩, ⟨false, 2158334140902503415⟩⟩ ⟨⟨false, 18865024157463535⟩, ⟨false, 18865024157463535⟩⟩ ⟨⟨false, 147478446005059921⟩, ⟨false, 147478446005059921⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S10G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S10G0B0_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ supCol3N5S10G0B0.c ⟨⟨false, 2469799202773504070⟩, ⟨false, 2469799202773504070⟩⟩ ⟨⟨false, 2158334140902503415⟩, ⟨false, 2158334140902503415⟩⟩ ⟨⟨false, 18865024157463535⟩, ⟨false, 18865024157463535⟩⟩ ⟨⟨false, 147478446005059921⟩, ⟨false, 147478446005059921⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S10G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S10G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ supCol3N5S10G0B0.c ⟨⟨false, 2469799202773504070⟩, ⟨false, 2469799202773504070⟩⟩ ⟨⟨false, 2158334140902503415⟩, ⟨false, 2158334140902503415⟩⟩ ⟨⟨false, 18865024157463535⟩, ⟨false, 18865024157463535⟩⟩ ⟨⟨false, 147478446005059921⟩, ⟨false, 147478446005059921⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S10G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ supCol3N5S10G0B0.c ⟨⟨false, 2469799202773504070⟩, ⟨false, 2469799202773504070⟩⟩ ⟨⟨false, 2158334140902503415⟩, ⟨false, 2158334140902503415⟩⟩ ⟨⟨false, 18865024157463535⟩, ⟨false, 18865024157463535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S10G0B0.highPanels)) (congrArg₂ List.append supCol3N5S10G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ supCol3N5S10G0B0.c ⟨⟨false, 2469799202773504070⟩, ⟨false, 2469799202773504070⟩⟩ ⟨⟨false, 2158334140902503415⟩, ⟨false, 2158334140902503415⟩⟩ ⟨⟨false, 18865024157463535⟩, ⟨false, 18865024157463535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S10G0B0.highPanels)) (congrArg₂ List.append supCol3N5S10G0B0_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ supCol3N5S10G0B0.c ⟨⟨false, 2469799202773504070⟩, ⟨false, 2469799202773504070⟩⟩ ⟨⟨false, 2158334140902503415⟩, ⟨false, 2158334140902503415⟩⟩ ⟨⟨false, 18865024157463535⟩, ⟨false, 18865024157463535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S10G0B0.highPanels)) (congrArg₂ List.append supCol3N5S10G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ supCol3N5S10G0B0.c ⟨⟨false, 2469799202773504070⟩, ⟨false, 2469799202773504070⟩⟩ ⟨⟨false, 2158334140902503415⟩, ⟨false, 2158334140902503415⟩⟩ ⟨⟨false, 18865024157463535⟩, ⟨false, 18865024157463535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S10G0B0.highPanels))) = []))))))))
    supCol3N5S10G0B0_fin

private theorem supCol3N5S10G0_ok :
    checkSupportHGroupSpec [5] ⟨773, 640⟩ ⟨1547, 1280⟩ ⟨13, 5⟩ ⟨466807789, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469799202773504070⟩ supCol3N5S10G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S10G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S10G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S10G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip10_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip10 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip10_head supCol3N5Strip10_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S10G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S10G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
