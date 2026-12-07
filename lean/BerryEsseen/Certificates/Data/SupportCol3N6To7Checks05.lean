module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Data

/-!
# Bounded-Support Prawitz Cover `6 ≤ n ≤ 7` on `[237/200, 7361/4000]` — Kernel Verification (Slice 05)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N6To7Sl05_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl05_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl05_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip12_dbase :
    computeStripDBaseHi supCol3N6To7Strip12.rhoLo supCol3N6To7Strip12.rhoHi supCol3N6To7Strip12.R
      supCol3N6To7Strip12.bRhoHiHi supCol3N6To7Strip12.bRhoLoHi supCol3N6To7Strip12.sRhoLo = some ⟨false, 2513313048666144318⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip12_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip12 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S12G0_head :
    checkSupportHGroupHeader ⟨101, 80⟩ supCol3N6To7S12G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S12G0B0_bds :
    computeSubcellBounds ⟨5, 4⟩ ⟨101, 80⟩ ⟨3, 1⟩ ⟨917451573, 1000000000⟩ ⟨false, 2513313048666144318⟩
      ⟨79207, 100000⟩ ⟨1, 1⟩ supCol3N6To7S12G0B0 =
      some (⟨⟨false, 2513313048666144318⟩, ⟨false, 2513313048666144318⟩⟩, ⟨⟨false, 2536427310135063354⟩, ⟨false, 2536427310135063354⟩⟩, ⟨⟨false, 24089297600083717⟩, ⟨false, 24089297600083717⟩⟩, ⟨⟨false, 166652540436714097⟩, ⟨false, 166652540436714097⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S12G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨5, 4⟩ ⟨101, 80⟩ ⟨3, 1⟩ supCol3N6To7S12G0B0.c
      ⟨⟨false, 2513313048666144318⟩, ⟨false, 2513313048666144318⟩⟩ ⟨⟨false, 2536427310135063354⟩, ⟨false, 2536427310135063354⟩⟩ ⟨⟨false, 24089297600083717⟩, ⟨false, 24089297600083717⟩⟩ ⟨⟨false, 166652540436714097⟩, ⟨false, 166652540436714097⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S12G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 18904291860595128⟩, ⟨false, 171921724834267321⟩), (⟨false, 19534639353721031⟩, ⟨false, 163693245941892046⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S12G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨5, 4⟩ ⟨101, 80⟩ ⟨3, 1⟩ supCol3N6To7S12G0B0.c
      ⟨⟨false, 2513313048666144318⟩, ⟨false, 2513313048666144318⟩⟩ ⟨⟨false, 2536427310135063354⟩, ⟨false, 2536427310135063354⟩⟩ ⟨⟨false, 24089297600083717⟩, ⟨false, 24089297600083717⟩⟩ ⟨⟨false, 166652540436714097⟩, ⟨false, 166652540436714097⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S12G0B0.lowPanels =
      [some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 11557971451681543⟩, ⟨false, 11580321126432693⟩), (⟨false, 9541721822721843⟩, ⟨false, 8377111994700594⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S12G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨5, 4⟩ ⟨101, 80⟩ ⟨3, 1⟩ supCol3N6To7S12G0B0.c
      ⟨⟨false, 2513313048666144318⟩, ⟨false, 2513313048666144318⟩⟩ ⟨⟨false, 2536427310135063354⟩, ⟨false, 2536427310135063354⟩⟩ ⟨⟨false, 24089297600083717⟩, ⟨false, 24089297600083717⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S12G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨167, 256⟩, [⟨false, 4281526816818258⟩, ⟨false, 2347554817720695⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S12G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨5, 4⟩ ⟨101, 80⟩ ⟨3, 1⟩ supCol3N6To7S12G0B0.c
      ⟨⟨false, 2513313048666144318⟩, ⟨false, 2513313048666144318⟩⟩ ⟨⟨false, 2536427310135063354⟩, ⟨false, 2536427310135063354⟩⟩ ⟨⟨false, 24089297600083717⟩, ⟨false, 24089297600083717⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S12G0B0.highPanels =
      [some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 18889715192974720⟩, ⟨false, 16265098429414551⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S12G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨5, 4⟩ ⟨101, 80⟩ ⟨3, 1⟩ ⟨917451573, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨79207, 100000⟩ ⟨1, 1⟩ supCol3N6To7S12G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 18904291860595128⟩, ⟨false, 171921724834267321⟩), (⟨false, 19534639353721031⟩, ⟨false, 163693245941892046⟩)]⟩,
      some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 11557971451681543⟩, ⟨false, 11580321126432693⟩), (⟨false, 9541721822721843⟩, ⟨false, 8377111994700594⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨167, 256⟩, [⟨false, 4281526816818258⟩, ⟨false, 2347554817720695⟩]⟩,
      some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 18889715192974720⟩, ⟨false, 16265098429414551⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S12G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨5, 4⟩ ⟨101, 80⟩ ⟨3, 1⟩ ⟨917451573, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2513313048666144318⟩ ⟨79207, 100000⟩ ⟨1, 1⟩ supCol3N6To7S12G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S12G0B0_bds supCol3N6To7Sl05_a0_eq supCol3N6To7Sl05_endN_eq supCol3N6To7Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨5, 4⟩ ⟨101, 80⟩ ⟨3, 1⟩ supCol3N6To7S12G0B0.c ⟨⟨false, 2513313048666144318⟩, ⟨false, 2513313048666144318⟩⟩ ⟨⟨false, 2536427310135063354⟩, ⟨false, 2536427310135063354⟩⟩ ⟨⟨false, 24089297600083717⟩, ⟨false, 24089297600083717⟩⟩ ⟨⟨false, 166652540436714097⟩, ⟨false, 166652540436714097⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S12G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S12G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨5, 4⟩ ⟨101, 80⟩ ⟨3, 1⟩ supCol3N6To7S12G0B0.c ⟨⟨false, 2513313048666144318⟩, ⟨false, 2513313048666144318⟩⟩ ⟨⟨false, 2536427310135063354⟩, ⟨false, 2536427310135063354⟩⟩ ⟨⟨false, 24089297600083717⟩, ⟨false, 24089297600083717⟩⟩ ⟨⟨false, 166652540436714097⟩, ⟨false, 166652540436714097⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S12G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S12G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨5, 4⟩ ⟨101, 80⟩ ⟨3, 1⟩ supCol3N6To7S12G0B0.c ⟨⟨false, 2513313048666144318⟩, ⟨false, 2513313048666144318⟩⟩ ⟨⟨false, 2536427310135063354⟩, ⟨false, 2536427310135063354⟩⟩ ⟨⟨false, 24089297600083717⟩, ⟨false, 24089297600083717⟩⟩ ⟨⟨false, 166652540436714097⟩, ⟨false, 166652540436714097⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S12G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨5, 4⟩ ⟨101, 80⟩ ⟨3, 1⟩ supCol3N6To7S12G0B0.c ⟨⟨false, 2513313048666144318⟩, ⟨false, 2513313048666144318⟩⟩ ⟨⟨false, 2536427310135063354⟩, ⟨false, 2536427310135063354⟩⟩ ⟨⟨false, 24089297600083717⟩, ⟨false, 24089297600083717⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S12G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S12G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨5, 4⟩ ⟨101, 80⟩ ⟨3, 1⟩ supCol3N6To7S12G0B0.c ⟨⟨false, 2513313048666144318⟩, ⟨false, 2513313048666144318⟩⟩ ⟨⟨false, 2536427310135063354⟩, ⟨false, 2536427310135063354⟩⟩ ⟨⟨false, 24089297600083717⟩, ⟨false, 24089297600083717⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S12G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S12G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨5, 4⟩ ⟨101, 80⟩ ⟨3, 1⟩ supCol3N6To7S12G0B0.c ⟨⟨false, 2513313048666144318⟩, ⟨false, 2513313048666144318⟩⟩ ⟨⟨false, 2536427310135063354⟩, ⟨false, 2536427310135063354⟩⟩ ⟨⟨false, 24089297600083717⟩, ⟨false, 24089297600083717⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S12G0B0.highPanels))) = []))))))
    supCol3N6To7S12G0B0_fin

private theorem supCol3N6To7S12G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨5, 4⟩ ⟨101, 80⟩ ⟨3, 1⟩ ⟨917451573, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2513313048666144318⟩ supCol3N6To7S12G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S12G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S12G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S12G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip12_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip12 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip12_head supCol3N6To7Strip12_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S12G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S12G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip13_dbase :
    computeStripDBaseHi supCol3N6To7Strip13.rhoLo supCol3N6To7Strip13.rhoHi supCol3N6To7Strip13.R
      supCol3N6To7Strip13.bRhoHiHi supCol3N6To7Strip13.bRhoLoHi supCol3N6To7Strip13.sRhoLo = some ⟨false, 2523467975514113903⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip13_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip13 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S13G0_head :
    checkSupportHGroupHeader ⟨51, 40⟩ supCol3N6To7S13G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S13G0B0_bds :
    computeSubcellBounds ⟨101, 80⟩ ⟨51, 40⟩ ⟨3, 1⟩ ⟨57109973, 62500000⟩ ⟨false, 2523467975514113903⟩
      ⟨78431, 100000⟩ ⟨1, 1⟩ supCol3N6To7S13G0B0 =
      some (⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩, ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩, ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩, ⟨⟨false, 170862082266667403⟩, ⟨false, 170862082266667403⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S13G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨101, 80⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N6To7S13G0B0.c
      ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 170862082266667403⟩, ⟨false, 170862082266667403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S13G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 19353300351185088⟩, ⟨false, 171921724834267321⟩), (⟨false, 20000982347672041⟩, ⟨false, 163693245941892046⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S13G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨101, 80⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N6To7S13G0B0.c
      ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 170862082266667403⟩, ⟨false, 170862082266667403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S13G0B0.lowPanels =
      [some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 12025579893612806⟩, ⟨false, 11606863323946261⟩), (⟨false, 9976867705135931⟩, ⟨false, 8403627552319432⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S13G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨101, 80⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N6To7S13G0B0.c
      ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S13G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨2351, 3072⟩, [⟨false, 8621452558239487⟩, ⟨false, 5414401363599144⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S13G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨101, 80⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N6To7S13G0B0.c
      ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S13G0B0.highPanels =
      [some ⟨⟨2351, 3072⟩, ⟨1023, 1024⟩, [⟨false, 15843068316431203⟩, ⟨false, 14335329628051143⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S13G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨101, 80⟩ ⟨51, 40⟩ ⟨3, 1⟩ ⟨57109973, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨78431, 100000⟩ ⟨1, 1⟩ supCol3N6To7S13G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 19353300351185088⟩, ⟨false, 171921724834267321⟩), (⟨false, 20000982347672041⟩, ⟨false, 163693245941892046⟩)]⟩,
      some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 12025579893612806⟩, ⟨false, 11606863323946261⟩), (⟨false, 9976867705135931⟩, ⟨false, 8403627552319432⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨2351, 3072⟩, [⟨false, 8621452558239487⟩, ⟨false, 5414401363599144⟩]⟩,
      some ⟨⟨2351, 3072⟩, ⟨1023, 1024⟩, [⟨false, 15843068316431203⟩, ⟨false, 14335329628051143⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S13G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨101, 80⟩ ⟨51, 40⟩ ⟨3, 1⟩ ⟨57109973, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2523467975514113903⟩ ⟨78431, 100000⟩ ⟨1, 1⟩ supCol3N6To7S13G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S13G0B0_bds supCol3N6To7Sl05_a0_eq supCol3N6To7Sl05_endN_eq supCol3N6To7Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨101, 80⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N6To7S13G0B0.c ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 170862082266667403⟩, ⟨false, 170862082266667403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S13G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S13G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨101, 80⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N6To7S13G0B0.c ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 170862082266667403⟩, ⟨false, 170862082266667403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S13G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S13G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨101, 80⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N6To7S13G0B0.c ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 170862082266667403⟩, ⟨false, 170862082266667403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S13G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨101, 80⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N6To7S13G0B0.c ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S13G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S13G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨101, 80⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N6To7S13G0B0.c ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S13G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S13G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨101, 80⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N6To7S13G0B0.c ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S13G0B0.highPanels))) = []))))))
    supCol3N6To7S13G0B0_fin

private theorem supCol3N6To7S13G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨101, 80⟩ ⟨51, 40⟩ ⟨3, 1⟩ ⟨57109973, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2523467975514113903⟩ supCol3N6To7S13G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S13G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S13G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S13G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip13_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip13 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip13_head supCol3N6To7Strip13_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S13G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S13G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip14_dbase :
    computeStripDBaseHi supCol3N6To7Strip14.rhoLo supCol3N6To7Strip14.rhoHi supCol3N6To7Strip14.R
      supCol3N6To7Strip14.bRhoHiHi supCol3N6To7Strip14.bRhoLoHi supCol3N6To7Strip14.sRhoLo = some ⟨false, 2543850097788726344⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip14_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip14 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S14G0_head :
    checkSupportHGroupHeader ⟨13, 10⟩ supCol3N6To7S14G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S14G0B0_bds :
    computeSubcellBounds ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ ⟨906438241, 1000000000⟩ ⟨false, 2543850097788726344⟩
      ⟨76923, 100000⟩ ⟨1, 1⟩ supCol3N6To7S14G0B0 =
      some (⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩, ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩, ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩, ⟨⟨false, 179060925091451601⟩, ⟨false, 179060925091451601⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S14G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N6To7S14G0B0.c
      ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 179060925091451601⟩, ⟨false, 179060925091451601⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S14G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1043, 5120⟩, [(⟨false, 14036737459256846⟩, ⟨false, 160328404299022808⟩), (⟨false, 14992013198025128⟩, ⟨false, 154180183356311311⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S14G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N6To7S14G0B0.c
      ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 179060925091451601⟩, ⟨false, 179060925091451601⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S14G0B0.lowPanels =
      [some ⟨⟨1043, 5120⟩, ⟨7, 20⟩, [(⟨false, 18339416729097406⟩, ⟨false, 23150773879099280⟩), (⟨false, 15907460165463550⟩, ⟨false, 17865003614288226⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S14G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N6To7S14G0B0.c
      ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S14G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨165, 256⟩, [⟨false, 4850143707007218⟩, ⟨false, 2676689689705054⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S14G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N6To7S14G0B0.c
      ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S14G0B0.highPanels =
      [some ⟨⟨165, 256⟩, ⟨1023, 1024⟩, [⟨false, 21331850304745397⟩, ⟨false, 18527751905788958⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S14G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ ⟨906438241, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨76923, 100000⟩ ⟨1, 1⟩ supCol3N6To7S14G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1043, 5120⟩, [(⟨false, 14036737459256846⟩, ⟨false, 160328404299022808⟩), (⟨false, 14992013198025128⟩, ⟨false, 154180183356311311⟩)]⟩,
      some ⟨⟨1043, 5120⟩, ⟨7, 20⟩, [(⟨false, 18339416729097406⟩, ⟨false, 23150773879099280⟩), (⟨false, 15907460165463550⟩, ⟨false, 17865003614288226⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨165, 256⟩, [⟨false, 4850143707007218⟩, ⟨false, 2676689689705054⟩]⟩,
      some ⟨⟨165, 256⟩, ⟨1023, 1024⟩, [⟨false, 21331850304745397⟩, ⟨false, 18527751905788958⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S14G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ ⟨906438241, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2543850097788726344⟩ ⟨76923, 100000⟩ ⟨1, 1⟩ supCol3N6To7S14G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S14G0B0_bds supCol3N6To7Sl05_a0_eq supCol3N6To7Sl05_endN_eq supCol3N6To7Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N6To7S14G0B0.c ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 179060925091451601⟩, ⟨false, 179060925091451601⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S14G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S14G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N6To7S14G0B0.c ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 179060925091451601⟩, ⟨false, 179060925091451601⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S14G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S14G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N6To7S14G0B0.c ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 179060925091451601⟩, ⟨false, 179060925091451601⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S14G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N6To7S14G0B0.c ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S14G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S14G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N6To7S14G0B0.c ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S14G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S14G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N6To7S14G0B0.c ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S14G0B0.highPanels))) = []))))))
    supCol3N6To7S14G0B0_fin

private theorem supCol3N6To7S14G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ ⟨906438241, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2543850097788726344⟩ supCol3N6To7S14G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S14G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S14G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S14G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip14_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip14 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip14_head supCol3N6To7Strip14_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S14G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S14G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip15_dbase :
    computeStripDBaseHi supCol3N6To7Strip15.rhoLo supCol3N6To7Strip15.rhoHi supCol3N6To7Strip15.R
      supCol3N6To7Strip15.bRhoHiHi supCol3N6To7Strip15.bRhoLoHi supCol3N6To7Strip15.sRhoLo = some ⟨false, 2564327775350562106⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip15_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip15 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S15G0_head :
    checkSupportHGroupHeader ⟨53, 40⟩ supCol3N6To7S15G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S15G0B0_bds :
    computeSubcellBounds ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ ⟨179839959, 200000000⟩ ⟨false, 2564327775350562106⟩
      ⟨75471, 100000⟩ ⟨1, 1⟩ supCol3N6To7S15G0B0 =
      some (⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩, ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩, ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩, ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S15G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N6To7S15G0B0.c
      ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S15G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 20769437310708164⟩, ⟨false, 172848345191214987⟩), (⟨false, 21519655533607276⟩, ⟨false, 164658346294291593⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S15G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N6To7S15G0B0.c
      ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S15G0B0.lowPanels =
      [some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 13342485714064968⟩, ⟨false, 12013213779601736⟩), (⟨false, 11164390637328316⟩, ⟨false, 8743085823591632⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S15G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N6To7S15G0B0.c
      ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S15G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨335, 512⟩, [⟨false, 6056678539982654⟩, ⟨false, 3470068315391178⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S15G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N6To7S15G0B0.c
      ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S15G0B0.highPanels =
      [some ⟨⟨335, 512⟩, ⟨1023, 1024⟩, [⟨false, 21479969274151153⟩, ⟨false, 18717535643338741⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S15G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ ⟨179839959, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨75471, 100000⟩ ⟨1, 1⟩ supCol3N6To7S15G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 20769437310708164⟩, ⟨false, 172848345191214987⟩), (⟨false, 21519655533607276⟩, ⟨false, 164658346294291593⟩)]⟩,
      some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 13342485714064968⟩, ⟨false, 12013213779601736⟩), (⟨false, 11164390637328316⟩, ⟨false, 8743085823591632⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨335, 512⟩, [⟨false, 6056678539982654⟩, ⟨false, 3470068315391178⟩]⟩,
      some ⟨⟨335, 512⟩, ⟨1023, 1024⟩, [⟨false, 21479969274151153⟩, ⟨false, 18717535643338741⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S15G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ ⟨179839959, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2564327775350562106⟩ ⟨75471, 100000⟩ ⟨1, 1⟩ supCol3N6To7S15G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S15G0B0_bds supCol3N6To7Sl05_a0_eq supCol3N6To7Sl05_endN_eq supCol3N6To7Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N6To7S15G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S15G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S15G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N6To7S15G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S15G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S15G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N6To7S15G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S15G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N6To7S15G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S15G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S15G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N6To7S15G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S15G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S15G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N6To7S15G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S15G0B0.highPanels))) = []))))))
    supCol3N6To7S15G0B0_fin

private theorem supCol3N6To7S15G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ ⟨179839959, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2564327775350562106⟩ supCol3N6To7S15G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S15G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S15G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S15G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip15_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip15 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip15_head supCol3N6To7Strip15_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S15G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S15G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip16_dbase :
    computeStripDBaseHi supCol3N6To7Strip16.rhoLo supCol3N6To7Strip16.rhoHi supCol3N6To7Strip16.R
      supCol3N6To7Strip16.bRhoHiHi supCol3N6To7Strip16.bRhoLoHi supCol3N6To7Strip16.sRhoLo = some ⟨false, 2584900044357243335⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip16_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip16 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S16G0_head :
    checkSupportHGroupHeader ⟨27, 20⟩ supCol3N6To7S16G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S16G0B0_bds :
    computeSubcellBounds ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ ⟨446021697, 500000000⟩ ⟨false, 2584900044357243335⟩
      ⟨37037, 50000⟩ ⟨1, 1⟩ supCol3N6To7S16G0B0 =
      some (⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩, ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩, ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩, ⟨⟨false, 194707490991098794⟩, ⟨false, 194707490991098794⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S16G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N6To7S16G0B0.c
      ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 194707490991098794⟩, ⟨false, 194707490991098794⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S16G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨789, 2560⟩, [(⟨false, 31558771487137433⟩, ⟨false, 182191595050975969⟩), (⟨false, 31281843784593780⟩, ⟨false, 171692892383458283⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S16G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N6To7S16G0B0.c
      ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 194707490991098794⟩, ⟨false, 194707490991098794⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S16G0B0.lowPanels =
      [some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 5051560567088383⟩, ⟨false, 2774709846923292⟩), (⟨false, 3949729330048573⟩, ⟨false, 1836113735829546⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S16G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N6To7S16G0B0.c
      ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S16G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨335, 512⟩, [⟨false, 6851183996403477⟩, ⟨false, 3982023607425502⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S16G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N6To7S16G0B0.c
      ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S16G0B0.highPanels =
      [some ⟨⟨335, 512⟩, ⟨1023, 1024⟩, [⟨false, 23048133098198228⟩, ⟨false, 20219232258782478⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S16G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ ⟨446021697, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨37037, 50000⟩ ⟨1, 1⟩ supCol3N6To7S16G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨789, 2560⟩, [(⟨false, 31558771487137433⟩, ⟨false, 182191595050975969⟩), (⟨false, 31281843784593780⟩, ⟨false, 171692892383458283⟩)]⟩,
      some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 5051560567088383⟩, ⟨false, 2774709846923292⟩), (⟨false, 3949729330048573⟩, ⟨false, 1836113735829546⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨335, 512⟩, [⟨false, 6851183996403477⟩, ⟨false, 3982023607425502⟩]⟩,
      some ⟨⟨335, 512⟩, ⟨1023, 1024⟩, [⟨false, 23048133098198228⟩, ⟨false, 20219232258782478⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S16G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ ⟨446021697, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2584900044357243335⟩ ⟨37037, 50000⟩ ⟨1, 1⟩ supCol3N6To7S16G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S16G0B0_bds supCol3N6To7Sl05_a0_eq supCol3N6To7Sl05_endN_eq supCol3N6To7Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N6To7S16G0B0.c ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 194707490991098794⟩, ⟨false, 194707490991098794⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S16G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S16G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N6To7S16G0B0.c ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 194707490991098794⟩, ⟨false, 194707490991098794⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S16G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S16G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N6To7S16G0B0.c ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 194707490991098794⟩, ⟨false, 194707490991098794⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S16G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N6To7S16G0B0.c ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S16G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S16G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N6To7S16G0B0.c ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S16G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S16G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N6To7S16G0B0.c ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S16G0B0.highPanels))) = []))))))
    supCol3N6To7S16G0B0_fin

private theorem supCol3N6To7S16G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ ⟨446021697, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2584900044357243335⟩ supCol3N6To7S16G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S16G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S16G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S16G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip16_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip16 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip16_head supCol3N6To7Strip16_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S16G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S16G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip17_dbase :
    computeStripDBaseHi supCol3N6To7Strip17.rhoLo supCol3N6To7Strip17.rhoHi supCol3N6To7Strip17.R
      supCol3N6To7Strip17.bRhoHiHi supCol3N6To7Strip17.bRhoLoHi supCol3N6To7Strip17.sRhoLo = some ⟨false, 2605565942119313687⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip17_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip17 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S17G0_head :
    checkSupportHGroupHeader ⟨11, 8⟩ supCol3N6To7S17G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S17G0B0_bds :
    computeSubcellBounds ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ ⟨884968203, 1000000000⟩ ⟨false, 2605565942119313687⟩
      ⟨72727, 100000⟩ ⟨1, 1⟩ supCol3N6To7S17G0B0 =
      some (⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩, ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩, ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩, ⟨⟨false, 202214262812786378⟩, ⟨false, 202214262812786378⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S17G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N6To7S17G0B0.c
      ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 202214262812786378⟩, ⟨false, 202214262812786378⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S17G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 38588610282639359⟩, ⟨false, 186393846000179902⟩), (⟨false, 37297850111928550⟩, ⟨false, 174947378885410078⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S17G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N6To7S17G0B0.c
      ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S17G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨169, 256⟩, [⟨false, 7879502125974268⟩, ⟨false, 4665493194624259⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S17G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N6To7S17G0B0.c
      ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S17G0B0.highPanels =
      [some ⟨⟨169, 256⟩, ⟨1023, 1024⟩, [⟨false, 23131058255461589⟩, ⟨false, 20323717944981482⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S17G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ ⟨884968203, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨72727, 100000⟩ ⟨1, 1⟩ supCol3N6To7S17G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 38588610282639359⟩, ⟨false, 186393846000179902⟩), (⟨false, 37297850111928550⟩, ⟨false, 174947378885410078⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨169, 256⟩, [⟨false, 7879502125974268⟩, ⟨false, 4665493194624259⟩]⟩,
      some ⟨⟨169, 256⟩, ⟨1023, 1024⟩, [⟨false, 23131058255461589⟩, ⟨false, 20323717944981482⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S17G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ ⟨884968203, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2605565942119313687⟩ ⟨72727, 100000⟩ ⟨1, 1⟩ supCol3N6To7S17G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S17G0B0_bds supCol3N6To7Sl05_a0_eq supCol3N6To7Sl05_endN_eq supCol3N6To7Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N6To7S17G0B0.c ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 202214262812786378⟩, ⟨false, 202214262812786378⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S17G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S17G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N6To7S17G0B0.c ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 202214262812786378⟩, ⟨false, 202214262812786378⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S17G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N6To7S17G0B0.c ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S17G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S17G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N6To7S17G0B0.c ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S17G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S17G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N6To7S17G0B0.c ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S17G0B0.highPanels))) = []))))))
    supCol3N6To7S17G0B0_fin

private theorem supCol3N6To7S17G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ ⟨884968203, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2605565942119313687⟩ supCol3N6To7S17G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S17G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S17G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S17G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip17_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip17 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip17_head supCol3N6To7Strip17_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S17G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S17G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip18_dbase :
    computeStripDBaseHi supCol3N6To7Strip18.rhoLo supCol3N6To7Strip18.rhoHi supCol3N6To7Strip18.R
      supCol3N6To7Strip18.bRhoHiHi supCol3N6To7Strip18.bRhoLoHi supCol3N6To7Strip18.sRhoLo = some ⟨false, 2626324501335630797⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip18_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip18 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S18G0_head :
    checkSupportHGroupHeader ⟨7, 5⟩ supCol3N6To7S18G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S18G0B0_bds :
    computeSubcellBounds ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ ⟨877973383, 1000000000⟩ ⟨false, 2626324501335630797⟩
      ⟨17857, 25000⟩ ⟨1, 1⟩ supCol3N6To7S18G0B0 =
      some (⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩, ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩, ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩, ⟨⟨false, 209541059612176342⟩, ⟨false, 209541059612176342⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S18G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N6To7S18G0B0.c
      ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 209541059612176342⟩, ⟨false, 209541059612176342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S18G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 40109380281260446⟩, ⟨false, 187794629479588292⟩), (⟨false, 38964297202677668⟩, ⟨false, 176335365202860093⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S18G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N6To7S18G0B0.c
      ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S18G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨341, 512⟩, [⟨false, 8988939066305931⟩, ⟨false, 5417167082287298⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S18G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N6To7S18G0B0.c
      ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S18G0B0.highPanels =
      [some ⟨⟨341, 512⟩, ⟨1023, 1024⟩, [⟨false, 23169336343670257⟩, ⟨false, 20392162164035979⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S18G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ ⟨877973383, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨17857, 25000⟩ ⟨1, 1⟩ supCol3N6To7S18G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 40109380281260446⟩, ⟨false, 187794629479588292⟩), (⟨false, 38964297202677668⟩, ⟨false, 176335365202860093⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨341, 512⟩, [⟨false, 8988939066305931⟩, ⟨false, 5417167082287298⟩]⟩,
      some ⟨⟨341, 512⟩, ⟨1023, 1024⟩, [⟨false, 23169336343670257⟩, ⟨false, 20392162164035979⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S18G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ ⟨877973383, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2626324501335630797⟩ ⟨17857, 25000⟩ ⟨1, 1⟩ supCol3N6To7S18G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S18G0B0_bds supCol3N6To7Sl05_a0_eq supCol3N6To7Sl05_endN_eq supCol3N6To7Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N6To7S18G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 209541059612176342⟩, ⟨false, 209541059612176342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S18G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S18G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N6To7S18G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 209541059612176342⟩, ⟨false, 209541059612176342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S18G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N6To7S18G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S18G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S18G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N6To7S18G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S18G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S18G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N6To7S18G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S18G0B0.highPanels))) = []))))))
    supCol3N6To7S18G0B0_fin

private theorem supCol3N6To7S18G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ ⟨877973383, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2626324501335630797⟩ supCol3N6To7S18G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S18G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S18G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S18G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip18_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip18 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip18_head supCol3N6To7Strip18_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S18G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S18G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip19_dbase :
    computeStripDBaseHi supCol3N6To7Strip19.rhoLo supCol3N6To7Strip19.rhoHi supCol3N6To7Strip19.R
      supCol3N6To7Strip19.bRhoHiHi supCol3N6To7Strip19.bRhoLoHi supCol3N6To7Strip19.sRhoLo = some ⟨false, 2655322346613132273⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip19_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip19 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S19G0_head :
    checkSupportHGroupHeader ⟨57, 40⟩ supCol3N6To7S19G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S19G0B0_bds :
    computeSubcellBounds ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ ⟨435529049, 500000000⟩ ⟨false, 2655322346613132273⟩
      ⟨2807, 4000⟩ ⟨1, 1⟩ supCol3N6To7S19G0B0 =
      some (⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩, ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩, ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩, ⟨⟨false, 216706548361780745⟩, ⟨false, 216706548361780745⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S19G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N6To7S19G0B0.c
      ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 216706548361780745⟩, ⟨false, 216706548361780745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S19G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 41504052928306997⟩, ⟨false, 189164993917947655⟩), (⟨false, 40395511987838077⟩, ⟨false, 177681633102691834⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S19G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N6To7S19G0B0.c
      ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S19G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨327, 512⟩, [⟨false, 9173609005905560⟩, ⟨false, 5687119666716455⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S19G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N6To7S19G0B0.c
      ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S19G0B0.highPanels =
      [some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 24740053238258144⟩, ⟨false, 21635230742011371⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S19G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ ⟨435529049, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2807, 4000⟩ ⟨1, 1⟩ supCol3N6To7S19G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 41504052928306997⟩, ⟨false, 189164993917947655⟩), (⟨false, 40395511987838077⟩, ⟨false, 177681633102691834⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨327, 512⟩, [⟨false, 9173609005905560⟩, ⟨false, 5687119666716455⟩]⟩,
      some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 24740053238258144⟩, ⟨false, 21635230742011371⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S19G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ ⟨435529049, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2655322346613132273⟩ ⟨2807, 4000⟩ ⟨1, 1⟩ supCol3N6To7S19G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S19G0B0_bds supCol3N6To7Sl05_a0_eq supCol3N6To7Sl05_endN_eq supCol3N6To7Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N6To7S19G0B0.c ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 216706548361780745⟩, ⟨false, 216706548361780745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S19G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S19G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N6To7S19G0B0.c ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 216706548361780745⟩, ⟨false, 216706548361780745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S19G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N6To7S19G0B0.c ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S19G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S19G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N6To7S19G0B0.c ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S19G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S19G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N6To7S19G0B0.c ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S19G0B0.highPanels))) = []))))))
    supCol3N6To7S19G0B0_fin

private theorem supCol3N6To7S19G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ ⟨435529049, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2655322346613132273⟩ supCol3N6To7S19G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S19G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S19G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S19G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip19_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip19 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip19_head supCol3N6To7Strip19_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S19G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S19G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
