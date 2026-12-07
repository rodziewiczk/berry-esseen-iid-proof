module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Data

/-!
# Bounded-Support Prawitz Cover `6 ≤ n ≤ 7` on `[237/200, 7361/4000]` — Kernel Verification (Slice 04)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N6To7Sl04_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl04_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl04_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip04_dbase :
    computeStripDBaseHi supCol3N6To7Strip04.rhoLo supCol3N6To7Strip04.rhoHi supCol3N6To7Strip04.R
      supCol3N6To7Strip04.bRhoHiHi supCol3N6To7Strip04.bRhoLoHi supCol3N6To7Strip04.sRhoLo = some ⟨false, 2459899618062845782⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip04_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip04 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S04G0_head :
    checkSupportHGroupHeader ⟨957, 800⟩ supCol3N6To7S04G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S04G0B0_bds :
    computeSubcellBounds ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ ⟨937372807, 1000000000⟩ ⟨false, 2459899618062845782⟩
      ⟨41797, 50000⟩ ⟨1, 1⟩ supCol3N6To7S04G0B0 =
      some (⟨⟨false, 2459899618062845782⟩, ⟨false, 2459899618062845782⟩⟩, ⟨⟨false, 2098837812612348466⟩, ⟨false, 2098837812612348466⟩⟩, ⟨⟨false, 17689219663539349⟩, ⟨false, 17689219663539349⟩⟩, ⟨⟨false, 142808549288229974⟩, ⟨false, 142808549288229974⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S04G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ supCol3N6To7S04G0B0.c
      ⟨⟨false, 2459899618062845782⟩, ⟨false, 2459899618062845782⟩⟩ ⟨⟨false, 2098837812612348466⟩, ⟨false, 2098837812612348466⟩⟩ ⟨⟨false, 17689219663539349⟩, ⟨false, 17689219663539349⟩⟩ ⟨⟨false, 142808549288229974⟩, ⟨false, 142808549288229974⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S04G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨599, 5120⟩, [(⟨false, 3140299796632098⟩, ⟨false, 113108336558677597⟩), (⟨false, 3541668848391020⟩, ⟨false, 111175369099715487⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S04G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ supCol3N6To7S04G0B0.c
      ⟨⟨false, 2459899618062845782⟩, ⟨false, 2459899618062845782⟩⟩ ⟨⟨false, 2098837812612348466⟩, ⟨false, 2098837812612348466⟩⟩ ⟨⟨false, 17689219663539349⟩, ⟨false, 17689219663539349⟩⟩ ⟨⟨false, 142808549288229974⟩, ⟨false, 142808549288229974⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S04G0B0.lowPanels =
      [some ⟨⟨599, 5120⟩, ⟨7147, 25600⟩, [(⟨false, 17654774013497369⟩, ⟨false, 60221718595848915⟩), (⟨false, 17104778874024973⟩, ⟨false, 52482551018728088⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S04G0B0_low2 :
    evalSupportLowChunk16 [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ supCol3N6To7S04G0B0.c
      ⟨⟨false, 2459899618062845782⟩, ⟨false, 2459899618062845782⟩⟩ ⟨⟨false, 2098837812612348466⟩, ⟨false, 2098837812612348466⟩⟩ ⟨⟨false, 17689219663539349⟩, ⟨false, 17689219663539349⟩⟩ ⟨⟨false, 142808549288229974⟩, ⟨false, 142808549288229974⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S04G0B0.lowPanels =
      [some ⟨⟨7147, 25600⟩, ⟨17, 50⟩, [(⟨false, 5005562373324935⟩, ⟨false, 4536758445704964⟩), (⟨false, 3815096312614601⟩, ⟨false, 3050852937874058⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S04G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ supCol3N6To7S04G0B0.c
      ⟨⟨false, 2459899618062845782⟩, ⟨false, 2459899618062845782⟩⟩ ⟨⟨false, 2098837812612348466⟩, ⟨false, 2098837812612348466⟩⟩ ⟨⟨false, 17689219663539349⟩, ⟨false, 17689219663539349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S04G0B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨29, 50⟩, [⟨false, 2418587890455431⟩, ⟨false, 1232079450561858⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S04G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ supCol3N6To7S04G0B0.c
      ⟨⟨false, 2459899618062845782⟩, ⟨false, 2459899618062845782⟩⟩ ⟨⟨false, 2098837812612348466⟩, ⟨false, 2098837812612348466⟩⟩ ⟨⟨false, 17689219663539349⟩, ⟨false, 17689219663539349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S04G0B0.highPanels =
      [some ⟨⟨29, 50⟩, ⟨5463, 7168⟩, [⟨false, 3807796232475203⟩, ⟨false, 2514319863113322⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S04G0B0_high2 :
    evalSupportHighChunk16 [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ supCol3N6To7S04G0B0.c
      ⟨⟨false, 2459899618062845782⟩, ⟨false, 2459899618062845782⟩⟩ ⟨⟨false, 2098837812612348466⟩, ⟨false, 2098837812612348466⟩⟩ ⟨⟨false, 17689219663539349⟩, ⟨false, 17689219663539349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S04G0B0.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 16281426034832382⟩, ⟨false, 14748370302739134⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S04G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ ⟨937372807, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨41797, 50000⟩ ⟨1, 1⟩ supCol3N6To7S04G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨599, 5120⟩, [(⟨false, 3140299796632098⟩, ⟨false, 113108336558677597⟩), (⟨false, 3541668848391020⟩, ⟨false, 111175369099715487⟩)]⟩,
      some ⟨⟨599, 5120⟩, ⟨7147, 25600⟩, [(⟨false, 17654774013497369⟩, ⟨false, 60221718595848915⟩), (⟨false, 17104778874024973⟩, ⟨false, 52482551018728088⟩)]⟩,
      some ⟨⟨7147, 25600⟩, ⟨17, 50⟩, [(⟨false, 5005562373324935⟩, ⟨false, 4536758445704964⟩), (⟨false, 3815096312614601⟩, ⟨false, 3050852937874058⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨29, 50⟩, [⟨false, 2418587890455431⟩, ⟨false, 1232079450561858⟩]⟩,
      some ⟨⟨29, 50⟩, ⟨5463, 7168⟩, [⟨false, 3807796232475203⟩, ⟨false, 2514319863113322⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 16281426034832382⟩, ⟨false, 14748370302739134⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S04G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ ⟨937372807, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2459899618062845782⟩ ⟨41797, 50000⟩ ⟨1, 1⟩ supCol3N6To7S04G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S04G0B0_bds supCol3N6To7Sl04_a0_eq supCol3N6To7Sl04_endN_eq supCol3N6To7Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ supCol3N6To7S04G0B0.c ⟨⟨false, 2459899618062845782⟩, ⟨false, 2459899618062845782⟩⟩ ⟨⟨false, 2098837812612348466⟩, ⟨false, 2098837812612348466⟩⟩ ⟨⟨false, 17689219663539349⟩, ⟨false, 17689219663539349⟩⟩ ⟨⟨false, 142808549288229974⟩, ⟨false, 142808549288229974⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S04G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S04G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ supCol3N6To7S04G0B0.c ⟨⟨false, 2459899618062845782⟩, ⟨false, 2459899618062845782⟩⟩ ⟨⟨false, 2098837812612348466⟩, ⟨false, 2098837812612348466⟩⟩ ⟨⟨false, 17689219663539349⟩, ⟨false, 17689219663539349⟩⟩ ⟨⟨false, 142808549288229974⟩, ⟨false, 142808549288229974⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S04G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S04G0B0_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ supCol3N6To7S04G0B0.c ⟨⟨false, 2459899618062845782⟩, ⟨false, 2459899618062845782⟩⟩ ⟨⟨false, 2098837812612348466⟩, ⟨false, 2098837812612348466⟩⟩ ⟨⟨false, 17689219663539349⟩, ⟨false, 17689219663539349⟩⟩ ⟨⟨false, 142808549288229974⟩, ⟨false, 142808549288229974⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S04G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S04G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ supCol3N6To7S04G0B0.c ⟨⟨false, 2459899618062845782⟩, ⟨false, 2459899618062845782⟩⟩ ⟨⟨false, 2098837812612348466⟩, ⟨false, 2098837812612348466⟩⟩ ⟨⟨false, 17689219663539349⟩, ⟨false, 17689219663539349⟩⟩ ⟨⟨false, 142808549288229974⟩, ⟨false, 142808549288229974⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S04G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ supCol3N6To7S04G0B0.c ⟨⟨false, 2459899618062845782⟩, ⟨false, 2459899618062845782⟩⟩ ⟨⟨false, 2098837812612348466⟩, ⟨false, 2098837812612348466⟩⟩ ⟨⟨false, 17689219663539349⟩, ⟨false, 17689219663539349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S04G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S04G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ supCol3N6To7S04G0B0.c ⟨⟨false, 2459899618062845782⟩, ⟨false, 2459899618062845782⟩⟩ ⟨⟨false, 2098837812612348466⟩, ⟨false, 2098837812612348466⟩⟩ ⟨⟨false, 17689219663539349⟩, ⟨false, 17689219663539349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S04G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S04G0B0_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ supCol3N6To7S04G0B0.c ⟨⟨false, 2459899618062845782⟩, ⟨false, 2459899618062845782⟩⟩ ⟨⟨false, 2098837812612348466⟩, ⟨false, 2098837812612348466⟩⟩ ⟨⟨false, 17689219663539349⟩, ⟨false, 17689219663539349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S04G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S04G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ supCol3N6To7S04G0B0.c ⟨⟨false, 2459899618062845782⟩, ⟨false, 2459899618062845782⟩⟩ ⟨⟨false, 2098837812612348466⟩, ⟨false, 2098837812612348466⟩⟩ ⟨⟨false, 17689219663539349⟩, ⟨false, 17689219663539349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S04G0B0.highPanels))) = []))))))))
    supCol3N6To7S04G0B0_fin

private theorem supCol3N6To7S04G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨477, 400⟩ ⟨957, 800⟩ ⟨13, 5⟩ ⟨937372807, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2459899618062845782⟩ supCol3N6To7S04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S04G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S04G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S04G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip04_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip04 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip04_head supCol3N6To7Strip04_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S04G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S04G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip05_dbase :
    computeStripDBaseHi supCol3N6To7Strip05.rhoLo supCol3N6To7Strip05.rhoHi supCol3N6To7Strip05.R
      supCol3N6To7Strip05.bRhoHiHi supCol3N6To7Strip05.bRhoLoHi supCol3N6To7Strip05.sRhoLo = some ⟨false, 2462904525803005801⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip05_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip05 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S05G0_head :
    checkSupportHGroupHeader ⟨6, 5⟩ supCol3N6To7S05G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S05G0B0_bds :
    computeSubcellBounds ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ ⟨936229149, 1000000000⟩ ⟨false, 2462904525803005801⟩
      ⟨83333, 100000⟩ ⟨1, 1⟩ supCol3N6To7S05G0B0 =
      some (⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩, ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩, ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩, ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S05G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N6To7S05G0B0.c
      ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S05G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1757, 12800⟩, [(⟨false, 4833326884812988⟩, ⟨false, 126708732104097258⟩), (⟨false, 5385411010557137⟩, ⟨false, 123869914599341653⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S05G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N6To7S05G0B0.c
      ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S05G0B0.lowPanels =
      [some ⟨⟨1757, 12800⟩, ⟨3833, 12800⟩, [(⟨false, 18093486782938862⟩, ⟨false, 48666585466696639⟩), (⟨false, 17011009921857165⟩, ⟨false, 41220820954845231⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S05G0B0_low2 :
    evalSupportLowChunk16 [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N6To7S05G0B0.c
      ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S05G0B0.lowPanels =
      [some ⟨⟨3833, 12800⟩, ⟨17, 50⟩, [(⟨false, 3215997206160319⟩, ⟨false, 2495391013626408⟩), (⟨false, 2386759681991537⟩, ⟨false, 1622292495764671⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S05G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N6To7S05G0B0.c
      ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S05G0B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨59, 100⟩, [⟨false, 2533503706865054⟩, ⟨false, 1293877691889011⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S05G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N6To7S05G0B0.c
      ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S05G0B0.highPanels =
      [some ⟨⟨59, 100⟩, ⟨789, 896⟩, [⟨false, 13636753666496600⟩, ⟨false, 11026757982306287⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S05G0B0_high2 :
    evalSupportHighChunk16 [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N6To7S05G0B0.c
      ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S05G0B0.highPanels =
      [some ⟨⟨789, 896⟩, ⟨1023, 1024⟩, [⟨false, 6784795329060159⟩, ⟨false, 6575347725722003⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S05G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ ⟨936229149, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨83333, 100000⟩ ⟨1, 1⟩ supCol3N6To7S05G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1757, 12800⟩, [(⟨false, 4833326884812988⟩, ⟨false, 126708732104097258⟩), (⟨false, 5385411010557137⟩, ⟨false, 123869914599341653⟩)]⟩,
      some ⟨⟨1757, 12800⟩, ⟨3833, 12800⟩, [(⟨false, 18093486782938862⟩, ⟨false, 48666585466696639⟩), (⟨false, 17011009921857165⟩, ⟨false, 41220820954845231⟩)]⟩,
      some ⟨⟨3833, 12800⟩, ⟨17, 50⟩, [(⟨false, 3215997206160319⟩, ⟨false, 2495391013626408⟩), (⟨false, 2386759681991537⟩, ⟨false, 1622292495764671⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨59, 100⟩, [⟨false, 2533503706865054⟩, ⟨false, 1293877691889011⟩]⟩,
      some ⟨⟨59, 100⟩, ⟨789, 896⟩, [⟨false, 13636753666496600⟩, ⟨false, 11026757982306287⟩]⟩,
      some ⟨⟨789, 896⟩, ⟨1023, 1024⟩, [⟨false, 6784795329060159⟩, ⟨false, 6575347725722003⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S05G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ ⟨936229149, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2462904525803005801⟩ ⟨83333, 100000⟩ ⟨1, 1⟩ supCol3N6To7S05G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S05G0B0_bds supCol3N6To7Sl04_a0_eq supCol3N6To7Sl04_endN_eq supCol3N6To7Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N6To7S05G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S05G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S05G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N6To7S05G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S05G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S05G0B0_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N6To7S05G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S05G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S05G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N6To7S05G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S05G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N6To7S05G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S05G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S05G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N6To7S05G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S05G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S05G0B0_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N6To7S05G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S05G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S05G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N6To7S05G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S05G0B0.highPanels))) = []))))))))
    supCol3N6To7S05G0B0_fin

private theorem supCol3N6To7S05G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨957, 800⟩ ⟨6, 5⟩ ⟨13, 5⟩ ⟨936229149, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2462904525803005801⟩ supCol3N6To7S05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S05G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S05G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S05G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip05_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip05 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip05_head supCol3N6To7Strip05_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S05G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S05G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip06_dbase :
    computeStripDBaseHi supCol3N6To7Strip06.rhoLo supCol3N6To7Strip06.rhoHi supCol3N6To7Strip06.R
      supCol3N6To7Strip06.bRhoHiHi supCol3N6To7Strip06.bRhoLoHi supCol3N6To7Strip06.sRhoLo = some ⟨false, 2467917674077316852⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip06_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip06 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S06G0_head :
    checkSupportHGroupHeader ⟨193, 160⟩ supCol3N6To7S06G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S06G0B0_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ ⟨467163681, 500000000⟩ ⟨false, 2467917674077316852⟩
      ⟨82901, 100000⟩ ⟨1, 1⟩ supCol3N6To7S06G0B0 =
      some (⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩, ⟨⟨false, 2239961780379016986⟩, ⟨false, 2239961780379016986⟩⟩, ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩, ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S06G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ supCol3N6To7S06G0B0.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2239961780379016986⟩, ⟨false, 2239961780379016986⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S06G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨599, 5120⟩, [(⟨false, 3221873057660616⟩, ⟨false, 113108336558677597⟩), (⟨false, 3633684186914524⟩, ⟨false, 111175369099715487⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S06G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ supCol3N6To7S06G0B0.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2239961780379016986⟩, ⟨false, 2239961780379016986⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S06G0B0.lowPanels =
      [some ⟨⟨599, 5120⟩, ⟨7147, 25600⟩, [(⟨false, 18098733711041794⟩, ⟨false, 60221718595848915⟩), (⟨false, 17532911452153880⟩, ⟨false, 52482551018728088⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S06G0B0_low2 :
    evalSupportLowChunk16 [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ supCol3N6To7S06G0B0.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2239961780379016986⟩, ⟨false, 2239961780379016986⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S06G0B0.lowPanels =
      [some ⟨⟨7147, 25600⟩, ⟨17, 50⟩, [(⟨false, 5148545194365839⟩, ⟨false, 4536758445704964⟩), (⟨false, 3931734158261063⟩, ⟨false, 3050852937874058⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S06G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ supCol3N6To7S06G0B0.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2239961780379016986⟩, ⟨false, 2239961780379016986⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S06G0B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨29, 50⟩, [⟨false, 2561003772272000⟩, ⟨false, 1311574878482208⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S06G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ supCol3N6To7S06G0B0.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2239961780379016986⟩, ⟨false, 2239961780379016986⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S06G0B0.highPanels =
      [some ⟨⟨29, 50⟩, ⟨2335, 3072⟩, [⟨false, 3954972660361453⟩, ⟨false, 2622917354037242⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S06G0B0_high2 :
    evalSupportHighChunk16 [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ supCol3N6To7S06G0B0.c
      ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2239961780379016986⟩, ⟨false, 2239961780379016986⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S06G0B0.highPanels =
      [some ⟨⟨2335, 3072⟩, ⟨1023, 1024⟩, [⟨false, 16816102028191671⟩, ⟨false, 15265845656960083⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S06G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨82901, 100000⟩ ⟨1, 1⟩ supCol3N6To7S06G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨599, 5120⟩, [(⟨false, 3221873057660616⟩, ⟨false, 113108336558677597⟩), (⟨false, 3633684186914524⟩, ⟨false, 111175369099715487⟩)]⟩,
      some ⟨⟨599, 5120⟩, ⟨7147, 25600⟩, [(⟨false, 18098733711041794⟩, ⟨false, 60221718595848915⟩), (⟨false, 17532911452153880⟩, ⟨false, 52482551018728088⟩)]⟩,
      some ⟨⟨7147, 25600⟩, ⟨17, 50⟩, [(⟨false, 5148545194365839⟩, ⟨false, 4536758445704964⟩), (⟨false, 3931734158261063⟩, ⟨false, 3050852937874058⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨29, 50⟩, [⟨false, 2561003772272000⟩, ⟨false, 1311574878482208⟩]⟩,
      some ⟨⟨29, 50⟩, ⟨2335, 3072⟩, [⟨false, 3954972660361453⟩, ⟨false, 2622917354037242⟩]⟩,
      some ⟨⟨2335, 3072⟩, ⟨1023, 1024⟩, [⟨false, 16816102028191671⟩, ⟨false, 15265845656960083⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S06G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ ⟨82901, 100000⟩ ⟨1, 1⟩ supCol3N6To7S06G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S06G0B0_bds supCol3N6To7Sl04_a0_eq supCol3N6To7Sl04_endN_eq supCol3N6To7Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ supCol3N6To7S06G0B0.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2239961780379016986⟩, ⟨false, 2239961780379016986⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S06G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S06G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ supCol3N6To7S06G0B0.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2239961780379016986⟩, ⟨false, 2239961780379016986⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S06G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S06G0B0_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ supCol3N6To7S06G0B0.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2239961780379016986⟩, ⟨false, 2239961780379016986⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S06G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S06G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ supCol3N6To7S06G0B0.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2239961780379016986⟩, ⟨false, 2239961780379016986⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 146600899813398675⟩, ⟨false, 146600899813398675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S06G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ supCol3N6To7S06G0B0.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2239961780379016986⟩, ⟨false, 2239961780379016986⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S06G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S06G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ supCol3N6To7S06G0B0.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2239961780379016986⟩, ⟨false, 2239961780379016986⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S06G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S06G0B0_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ supCol3N6To7S06G0B0.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2239961780379016986⟩, ⟨false, 2239961780379016986⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S06G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S06G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ supCol3N6To7S06G0B0.c ⟨⟨false, 2467917674077316852⟩, ⟨false, 2467917674077316852⟩⟩ ⟨⟨false, 2239961780379016986⟩, ⟨false, 2239961780379016986⟩⟩ ⟨⟨false, 18641185666345077⟩, ⟨false, 18641185666345077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S06G0B0.highPanels))) = []))))))))
    supCol3N6To7S06G0B0_fin

private theorem supCol3N6To7S06G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨6, 5⟩ ⟨193, 160⟩ ⟨3, 1⟩ ⟨467163681, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2467917674077316852⟩ supCol3N6To7S06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S06G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S06G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S06G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip06_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip06 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip06_head supCol3N6To7Strip06_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S06G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S06G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip07_dbase :
    computeStripDBaseHi supCol3N6To7Strip07.rhoLo supCol3N6To7Strip07.rhoHi supCol3N6To7Strip07.R
      supCol3N6To7Strip07.bRhoHiHi supCol3N6To7Strip07.bRhoLoHi supCol3N6To7Strip07.sRhoLo = some ⟨false, 2472937016998872157⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip07_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip07 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S07G0_head :
    checkSupportHGroupHeader ⟨97, 80⟩ supCol3N6To7S07G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S07G0B0_bds :
    computeSubcellBounds ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ ⟨233107737, 250000000⟩ ⟨false, 2472937016998872157⟩
      ⟨41237, 50000⟩ ⟨1, 1⟩ supCol3N6To7S07G0B0 =
      some (⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩, ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩, ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩, ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S07G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N6To7S07G0B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S07G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨123, 1024⟩, [(⟨false, 3276682609869393⟩, ⟨false, 115981433002427332⟩), (⟨false, 3695431596838481⟩, ⟨false, 114000140971250759⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S07G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N6To7S07G0B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S07G0B0.lowPanels =
      [some ⟨⟨123, 1024⟩, ⟨1471, 5120⟩, [(⟨false, 18433985426477357⟩, ⟨false, 61574084031119679⟩), (⟨false, 17848909569172236⟩, ⟨false, 53648947613263015⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S07G0B0_low2 :
    evalSupportLowChunk16 [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N6To7S07G0B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S07G0B0.lowPanels =
      [some ⟨⟨1471, 5120⟩, ⟨7, 20⟩, [(⟨false, 5206095138567717⟩, ⟨false, 4570001191058152⟩), (⟨false, 3968684421939962⟩, ⟨false, 3066585936532998⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S07G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N6To7S07G0B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S07G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨407, 700⟩, [⟨false, 2521792453861251⟩, ⟨false, 1295217864366043⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S07G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N6To7S07G0B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S07G0B0.highPanels =
      [some ⟨⟨407, 700⟩, ⟨12507, 16384⟩, [⟨false, 3152167881262754⟩, ⟨false, 2013146232782747⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S07G0B0_high2 :
    evalSupportHighChunk16 [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N6To7S07G0B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S07G0B0.highPanels =
      [some ⟨⟨12507, 16384⟩, ⟨1023, 1024⟩, [⟨false, 14240603727991512⟩, ⟨false, 12678662610456593⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S07G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨41237, 50000⟩ ⟨1, 1⟩ supCol3N6To7S07G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨123, 1024⟩, [(⟨false, 3276682609869393⟩, ⟨false, 115981433002427332⟩), (⟨false, 3695431596838481⟩, ⟨false, 114000140971250759⟩)]⟩,
      some ⟨⟨123, 1024⟩, ⟨1471, 5120⟩, [(⟨false, 18433985426477357⟩, ⟨false, 61574084031119679⟩), (⟨false, 17848909569172236⟩, ⟨false, 53648947613263015⟩)]⟩,
      some ⟨⟨1471, 5120⟩, ⟨7, 20⟩, [(⟨false, 5206095138567717⟩, ⟨false, 4570001191058152⟩), (⟨false, 3968684421939962⟩, ⟨false, 3066585936532998⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨407, 700⟩, [⟨false, 2521792453861251⟩, ⟨false, 1295217864366043⟩]⟩,
      some ⟨⟨407, 700⟩, ⟨12507, 16384⟩, [⟨false, 3152167881262754⟩, ⟨false, 2013146232782747⟩]⟩,
      some ⟨⟨12507, 16384⟩, ⟨1023, 1024⟩, [⟨false, 14240603727991512⟩, ⟨false, 12678662610456593⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S07G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ ⟨41237, 50000⟩ ⟨1, 1⟩ supCol3N6To7S07G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S07G0B0_bds supCol3N6To7Sl04_a0_eq supCol3N6To7Sl04_endN_eq supCol3N6To7Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N6To7S07G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S07G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S07G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N6To7S07G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S07G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S07G0B0_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N6To7S07G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S07G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S07G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N6To7S07G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S07G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N6To7S07G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S07G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S07G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N6To7S07G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S07G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S07G0B0_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N6To7S07G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S07G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S07G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N6To7S07G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S07G0B0.highPanels))) = []))))))))
    supCol3N6To7S07G0B0_fin

private theorem supCol3N6To7S07G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨193, 160⟩ ⟨97, 80⟩ ⟨3, 1⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ supCol3N6To7S07G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S07G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S07G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S07G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip07_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip07 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip07_head supCol3N6To7Strip07_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S07G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S07G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip08_dbase :
    computeStripDBaseHi supCol3N6To7Strip08.rhoLo supCol3N6To7Strip08.rhoHi supCol3N6To7Strip08.R
      supCol3N6To7Strip08.bRhoHiHi supCol3N6To7Strip08.bRhoLoHi supCol3N6To7Strip08.sRhoLo = some ⟨false, 2477962543038456668⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip08_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip08 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S08G0_head :
    checkSupportHGroupHeader ⟨39, 32⟩ supCol3N6To7S08G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S08G0B0_bds :
    computeSubcellBounds ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ ⟨930539897, 1000000000⟩ ⟨false, 2477962543038456668⟩
      ⟨82051, 100000⟩ ⟨1, 1⟩ supCol3N6To7S08G0B0 =
      some (⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩, ⟨⟨false, 2305843009213693955⟩, ⟨false, 2305843009213693955⟩⟩, ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩, ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S08G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ supCol3N6To7S08G0B0.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2305843009213693955⟩, ⟨false, 2305843009213693955⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S08G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 5075605004953666⟩, ⟨false, 129944772280592303⟩), (⟨false, 5654980889035735⟩, ⟨false, 127032215051774001⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S08G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ supCol3N6To7S08G0B0.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2305843009213693955⟩, ⟨false, 2305843009213693955⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S08G0B0.lowPanels =
      [some ⟨⟨361, 2560⟩, ⟨3263, 10240⟩, [(⟨false, 19890678253266638⟩, ⟨false, 50480204908262360⟩), (⟨false, 18549494366118846⟩, ⟨false, 42602584937074143⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S08G0B0_low2 :
    evalSupportLowChunk16 [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ supCol3N6To7S08G0B0.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2305843009213693955⟩, ⟨false, 2305843009213693955⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S08G0B0.lowPanels =
      [some ⟨⟨3263, 10240⟩, ⟨7, 20⟩, [(⟨false, 2479206252466931⟩, ⟨false, 1707678479757902⟩), (⟨false, 1813647498833728⟩, ⟨false, 1089213673111348⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S08G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ supCol3N6To7S08G0B0.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2305843009213693955⟩, ⟨false, 2305843009213693955⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S08G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨41, 64⟩, [⟨false, 3060804957716700⟩, ⟨false, 1597708899313802⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S08G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ supCol3N6To7S08G0B0.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2305843009213693955⟩, ⟨false, 2305843009213693955⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S08G0B0.highPanels =
      [some ⟨⟨41, 64⟩, ⟨7833, 8192⟩, [⟨false, 16475196490154094⟩, ⟨false, 13920475452743825⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S08G0B0_high2 :
    evalSupportHighChunk16 [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ supCol3N6To7S08G0B0.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2305843009213693955⟩, ⟨false, 2305843009213693955⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S08G0B0.highPanels =
      [some ⟨⟨7833, 8192⟩, ⟨1023, 1024⟩, [⟨false, 1046007211703256⟩, ⟨false, 1036199466255836⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S08G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨82051, 100000⟩ ⟨1, 1⟩ supCol3N6To7S08G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 5075605004953666⟩, ⟨false, 129944772280592303⟩), (⟨false, 5654980889035735⟩, ⟨false, 127032215051774001⟩)]⟩,
      some ⟨⟨361, 2560⟩, ⟨3263, 10240⟩, [(⟨false, 19890678253266638⟩, ⟨false, 50480204908262360⟩), (⟨false, 18549494366118846⟩, ⟨false, 42602584937074143⟩)]⟩,
      some ⟨⟨3263, 10240⟩, ⟨7, 20⟩, [(⟨false, 2479206252466931⟩, ⟨false, 1707678479757902⟩), (⟨false, 1813647498833728⟩, ⟨false, 1089213673111348⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨41, 64⟩, [⟨false, 3060804957716700⟩, ⟨false, 1597708899313802⟩]⟩,
      some ⟨⟨41, 64⟩, ⟨7833, 8192⟩, [⟨false, 16475196490154094⟩, ⟨false, 13920475452743825⟩]⟩,
      some ⟨⟨7833, 8192⟩, ⟨1023, 1024⟩, [⟨false, 1046007211703256⟩, ⟨false, 1036199466255836⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S08G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ ⟨82051, 100000⟩ ⟨1, 1⟩ supCol3N6To7S08G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S08G0B0_bds supCol3N6To7Sl04_a0_eq supCol3N6To7Sl04_endN_eq supCol3N6To7Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ supCol3N6To7S08G0B0.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2305843009213693955⟩, ⟨false, 2305843009213693955⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S08G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S08G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ supCol3N6To7S08G0B0.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2305843009213693955⟩, ⟨false, 2305843009213693955⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S08G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S08G0B0_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ supCol3N6To7S08G0B0.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2305843009213693955⟩, ⟨false, 2305843009213693955⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S08G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S08G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ supCol3N6To7S08G0B0.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2305843009213693955⟩, ⟨false, 2305843009213693955⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S08G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ supCol3N6To7S08G0B0.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2305843009213693955⟩, ⟨false, 2305843009213693955⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S08G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S08G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ supCol3N6To7S08G0B0.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2305843009213693955⟩, ⟨false, 2305843009213693955⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S08G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S08G0B0_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ supCol3N6To7S08G0B0.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2305843009213693955⟩, ⟨false, 2305843009213693955⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S08G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S08G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ supCol3N6To7S08G0B0.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2305843009213693955⟩, ⟨false, 2305843009213693955⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S08G0B0.highPanels))) = []))))))))
    supCol3N6To7S08G0B0_fin

private theorem supCol3N6To7S08G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨97, 80⟩ ⟨39, 32⟩ ⟨3, 1⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ supCol3N6To7S08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S08G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S08G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S08G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip08_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip08 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip08_head supCol3N6To7Strip08_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S08G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S08G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip09_dbase :
    computeStripDBaseHi supCol3N6To7Strip09.rhoLo supCol3N6To7Strip09.rhoHi supCol3N6To7Strip09.R
      supCol3N6To7Strip09.bRhoHiHi supCol3N6To7Strip09.bRhoLoHi supCol3N6To7Strip09.sRhoLo = some ⟨false, 2482994234902247816⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip09_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip09 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S09G0_head :
    checkSupportHGroupHeader ⟨49, 40⟩ supCol3N6To7S09G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S09G0B0_bds :
    computeSubcellBounds ⟨39, 32⟩ ⟨49, 40⟩ ⟨3, 1⟩ ⟨464327097, 500000000⟩ ⟨false, 2482994234902247816⟩
      ⟨2551, 3125⟩ ⟨1, 1⟩ supCol3N6To7S09G0B0 =
      some (⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩, ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩, ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩, ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S09G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨39, 32⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N6To7S09G0B0.c
      ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S09G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1043, 5120⟩, [(⟨false, 12345261115230521⟩, ⟨false, 159647373840607515⟩), (⟨false, 13164522029817413⟩, ⟨false, 153450782840694118⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S09G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨39, 32⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N6To7S09G0B0.c
      ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S09G0B0.lowPanels =
      [some ⟨⟨1043, 5120⟩, ⟨7, 20⟩, [(⟨false, 15610757337742700⟩, ⟨false, 22505127056637803⟩), (⟨false, 13383111689256129⟩, ⟨false, 17296866877552883⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S09G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨39, 32⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N6To7S09G0B0.c
      ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S09G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨333, 512⟩, [⟨false, 3318674788434342⟩, ⟨false, 1757684634587553⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S09G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨39, 32⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N6To7S09G0B0.c
      ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S09G0B0.highPanels =
      [some ⟨⟨333, 512⟩, ⟨1023, 1024⟩, [⟨false, 17937695263774800⟩, ⟨false, 15399514402720735⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S09G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨39, 32⟩ ⟨49, 40⟩ ⟨3, 1⟩ ⟨464327097, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2551, 3125⟩ ⟨1, 1⟩ supCol3N6To7S09G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1043, 5120⟩, [(⟨false, 12345261115230521⟩, ⟨false, 159647373840607515⟩), (⟨false, 13164522029817413⟩, ⟨false, 153450782840694118⟩)]⟩,
      some ⟨⟨1043, 5120⟩, ⟨7, 20⟩, [(⟨false, 15610757337742700⟩, ⟨false, 22505127056637803⟩), (⟨false, 13383111689256129⟩, ⟨false, 17296866877552883⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨333, 512⟩, [⟨false, 3318674788434342⟩, ⟨false, 1757684634587553⟩]⟩,
      some ⟨⟨333, 512⟩, ⟨1023, 1024⟩, [⟨false, 17937695263774800⟩, ⟨false, 15399514402720735⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S09G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨39, 32⟩ ⟨49, 40⟩ ⟨3, 1⟩ ⟨464327097, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2482994234902247816⟩ ⟨2551, 3125⟩ ⟨1, 1⟩ supCol3N6To7S09G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S09G0B0_bds supCol3N6To7Sl04_a0_eq supCol3N6To7Sl04_endN_eq supCol3N6To7Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨39, 32⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N6To7S09G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S09G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S09G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨39, 32⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N6To7S09G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S09G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S09G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨39, 32⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N6To7S09G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S09G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨39, 32⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N6To7S09G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S09G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S09G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨39, 32⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N6To7S09G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S09G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S09G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨39, 32⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N6To7S09G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S09G0B0.highPanels))) = []))))))
    supCol3N6To7S09G0B0_fin

private theorem supCol3N6To7S09G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨39, 32⟩ ⟨49, 40⟩ ⟨3, 1⟩ ⟨464327097, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2482994234902247816⟩ supCol3N6To7S09G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S09G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S09G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S09G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip09_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip09 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip09_head supCol3N6To7Strip09_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S09G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S09G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip10_dbase :
    computeStripDBaseHi supCol3N6To7Strip10.rhoLo supCol3N6To7Strip10.rhoHi supCol3N6To7Strip10.R
      supCol3N6To7Strip10.bRhoHiHi supCol3N6To7Strip10.bRhoLoHi supCol3N6To7Strip10.sRhoLo = some ⟨false, 2493076058456374795⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip10_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip10 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S10G0_head :
    checkSupportHGroupHeader ⟨99, 80⟩ supCol3N6To7S10G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S10G0B0_bds :
    computeSubcellBounds ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ ⟨462449391, 500000000⟩ ⟨false, 2493076058456374795⟩
      ⟨10101, 12500⟩ ⟨1, 1⟩ supCol3N6To7S10G0B0 =
      some (⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩, ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩, ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩, ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S10G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N6To7S10G0B0.c
      ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S10G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨123, 1024⟩, [(⟨false, 3471277400986466⟩, ⟨false, 115981433002427332⟩), (⟨false, 3914949727367970⟩, ⟨false, 114000140971250759⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S10G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N6To7S10G0B0.c
      ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S10G0B0.lowPanels =
      [some ⟨⟨123, 1024⟩, ⟨1471, 5120⟩, [(⟨false, 19446543030121576⟩, ⟨false, 61574084031119679⟩), (⟨false, 18845979447878494⟩, ⟨false, 53648947613263015⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S10G0B0_low2 :
    evalSupportLowChunk16 [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N6To7S10G0B0.c
      ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S10G0B0.lowPanels =
      [some ⟨⟨1471, 5120⟩, ⟨7, 20⟩, [(⟨false, 5543106082039246⟩, ⟨false, 4570092778210554⟩), (⟨false, 4235999238470055⟩, ⟨false, 3066675923200683⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S10G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N6To7S10G0B0.c
      ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S10G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨1709, 2800⟩, [⟨false, 3067005818623044⟩, ⟨false, 1597882914528449⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S10G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N6To7S10G0B0.c
      ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S10G0B0.highPanels =
      [some ⟨⟨1709, 2800⟩, ⟨1237, 1536⟩, [⟨false, 6192262596654213⟩, ⟨false, 4436692698628999⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S10G0B0_high2 :
    evalSupportHighChunk16 [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N6To7S10G0B0.c
      ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S10G0B0.highPanels =
      [some ⟨⟨1237, 1536⟩, ⟨1023, 1024⟩, [⟨false, 12630071135430887⟩, ⟨false, 11620928449062958⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S10G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ ⟨462449391, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨10101, 12500⟩ ⟨1, 1⟩ supCol3N6To7S10G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨123, 1024⟩, [(⟨false, 3471277400986466⟩, ⟨false, 115981433002427332⟩), (⟨false, 3914949727367970⟩, ⟨false, 114000140971250759⟩)]⟩,
      some ⟨⟨123, 1024⟩, ⟨1471, 5120⟩, [(⟨false, 19446543030121576⟩, ⟨false, 61574084031119679⟩), (⟨false, 18845979447878494⟩, ⟨false, 53648947613263015⟩)]⟩,
      some ⟨⟨1471, 5120⟩, ⟨7, 20⟩, [(⟨false, 5543106082039246⟩, ⟨false, 4570092778210554⟩), (⟨false, 4235999238470055⟩, ⟨false, 3066675923200683⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨1709, 2800⟩, [⟨false, 3067005818623044⟩, ⟨false, 1597882914528449⟩]⟩,
      some ⟨⟨1709, 2800⟩, ⟨1237, 1536⟩, [⟨false, 6192262596654213⟩, ⟨false, 4436692698628999⟩]⟩,
      some ⟨⟨1237, 1536⟩, ⟨1023, 1024⟩, [⟨false, 12630071135430887⟩, ⟨false, 11620928449062958⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S10G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ ⟨462449391, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2493076058456374795⟩ ⟨10101, 12500⟩ ⟨1, 1⟩ supCol3N6To7S10G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S10G0B0_bds supCol3N6To7Sl04_a0_eq supCol3N6To7Sl04_endN_eq supCol3N6To7Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N6To7S10G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S10G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S10G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N6To7S10G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S10G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S10G0B0_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N6To7S10G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S10G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S10G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N6To7S10G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S10G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N6To7S10G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S10G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S10G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N6To7S10G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S10G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S10G0B0_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N6To7S10G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S10G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S10G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N6To7S10G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S10G0B0.highPanels))) = []))))))))
    supCol3N6To7S10G0B0_fin

private theorem supCol3N6To7S10G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ ⟨462449391, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2493076058456374795⟩ supCol3N6To7S10G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S10G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S10G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S10G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip10_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip10 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip10_head supCol3N6To7Strip10_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S10G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S10G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip11_dbase :
    computeStripDBaseHi supCol3N6To7Strip11.rhoLo supCol3N6To7Strip11.rhoHi supCol3N6To7Strip11.R
      supCol3N6To7Strip11.bRhoHiHi supCol3N6To7Strip11.bRhoLoHi supCol3N6To7Strip11.sRhoLo = some ⟨false, 2503182368910338118⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip11_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip11 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S11G0_head :
    checkSupportHGroupHeader ⟨5, 4⟩ supCol3N6To7S11G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S11G0B0_bds :
    computeSubcellBounds ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ ⟨921164609, 1000000000⟩ ⟨false, 2503182368910338118⟩
      ⟨4, 5⟩ ⟨1, 1⟩ supCol3N6To7S11G0B0 =
      some (⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩, ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩, ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩, ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S11G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N6To7S11G0B0.c
      ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S11G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1043, 5120⟩, [(⟨false, 12779653881524026⟩, ⟨false, 160328404299022808⟩), (⟨false, 13647390091569598⟩, ⟨false, 154180183356311311⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S11G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N6To7S11G0B0.c
      ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S11G0B0.lowPanels =
      [some ⟨⟨1043, 5120⟩, ⟨7, 20⟩, [(⟨false, 16497534746530723⟩, ⟨false, 23143333959711145⟩), (⟨false, 14227843492626283⟩, ⟨false, 17856501843148730⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S11G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N6To7S11G0B0.c
      ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S11G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨83, 128⟩, [⟨false, 3814743969241893⟩, ⟨false, 2036765241069859⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S11G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N6To7S11G0B0.c
      ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S11G0B0.highPanels =
      [some ⟨⟨83, 128⟩, ⟨1023, 1024⟩, [⟨false, 18243418414485564⟩, ⟨false, 15651671895973537⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S11G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ ⟨921164609, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨4, 5⟩ ⟨1, 1⟩ supCol3N6To7S11G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1043, 5120⟩, [(⟨false, 12779653881524026⟩, ⟨false, 160328404299022808⟩), (⟨false, 13647390091569598⟩, ⟨false, 154180183356311311⟩)]⟩,
      some ⟨⟨1043, 5120⟩, ⟨7, 20⟩, [(⟨false, 16497534746530723⟩, ⟨false, 23143333959711145⟩), (⟨false, 14227843492626283⟩, ⟨false, 17856501843148730⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨83, 128⟩, [⟨false, 3814743969241893⟩, ⟨false, 2036765241069859⟩]⟩,
      some ⟨⟨83, 128⟩, ⟨1023, 1024⟩, [⟨false, 18243418414485564⟩, ⟨false, 15651671895973537⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S11G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ ⟨921164609, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2503182368910338118⟩ ⟨4, 5⟩ ⟨1, 1⟩ supCol3N6To7S11G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S11G0B0_bds supCol3N6To7Sl04_a0_eq supCol3N6To7Sl04_endN_eq supCol3N6To7Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N6To7S11G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S11G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S11G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N6To7S11G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S11G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S11G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N6To7S11G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S11G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N6To7S11G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S11G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S11G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N6To7S11G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S11G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S11G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N6To7S11G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S11G0B0.highPanels))) = []))))))
    supCol3N6To7S11G0B0_fin

private theorem supCol3N6To7S11G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ ⟨921164609, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2503182368910338118⟩ supCol3N6To7S11G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S11G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S11G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S11G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip11_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip11 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip11_head supCol3N6To7Strip11_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S11G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S11G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
