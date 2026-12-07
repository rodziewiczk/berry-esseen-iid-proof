module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 21)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl21_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl21_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl21_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip27_dbase :
    computeStripDBaseHi supCol3N5Strip27.rhoLo supCol3N5Strip27.rhoHi supCol3N5Strip27.R
      supCol3N5Strip27.bRhoHiHi supCol3N5Strip27.bRhoLoHi supCol3N5Strip27.sRhoLo = some ⟨false, 2564327775350562106⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip27_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip27 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S27G0_head :
    checkSupportHGroupHeader ⟨53, 40⟩ supCol3N5S27G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S27G0B0_bds :
    computeSubcellBounds ⟨209, 160⟩ ⟨53, 40⟩ ⟨117, 40⟩ ⟨179839959, 200000000⟩ ⟨false, 2564327775350562106⟩
      ⟨75471, 100000⟩ ⟨1, 1⟩ supCol3N5S27G0B0 =
      some (⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩, ⟨⟨false, 2838317071083599834⟩, ⟨false, 2838317071083599834⟩⟩, ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩, ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S27G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨209, 160⟩ ⟨53, 40⟩ ⟨117, 40⟩ supCol3N5S27G0B0.c
      ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2838317071083599834⟩, ⟨false, 2838317071083599834⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S27G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1753, 6400⟩, [(⟨false, 24345714059356630⟩, ⟨false, 188792570300328110⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S27G0B0_low1 :
    evalSupportLowChunk16 [5] ⟨209, 160⟩ ⟨53, 40⟩ ⟨117, 40⟩ supCol3N5S27G0B0.c
      ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2838317071083599834⟩, ⟨false, 2838317071083599834⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S27G0B0.lowPanels =
      [some ⟨⟨1753, 6400⟩, ⟨9, 25⟩, [(⟨false, 11982401704610311⟩, ⟨false, 10493979421814199⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S27G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨209, 160⟩ ⟨53, 40⟩ ⟨117, 40⟩ supCol3N5S27G0B0.c
      ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2838317071083599834⟩, ⟨false, 2838317071083599834⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S27G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨171, 256⟩, [⟨false, 9877636186922745⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S27G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨209, 160⟩ ⟨53, 40⟩ ⟨117, 40⟩ supCol3N5S27G0B0.c
      ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2838317071083599834⟩, ⟨false, 2838317071083599834⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S27G0B0.highPanels =
      [some ⟨⟨171, 256⟩, ⟨1023, 1024⟩, [⟨false, 24517761193170009⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S27G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨209, 160⟩ ⟨53, 40⟩ ⟨117, 40⟩ ⟨179839959, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨75471, 100000⟩ ⟨1, 1⟩ supCol3N5S27G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1753, 6400⟩, [(⟨false, 24345714059356630⟩, ⟨false, 188792570300328110⟩)]⟩,
      some ⟨⟨1753, 6400⟩, ⟨9, 25⟩, [(⟨false, 11982401704610311⟩, ⟨false, 10493979421814199⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨171, 256⟩, [⟨false, 9877636186922745⟩]⟩,
      some ⟨⟨171, 256⟩, ⟨1023, 1024⟩, [⟨false, 24517761193170009⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S27G0B0_ok :
    checkSupportSubcellSpec [5] ⟨209, 160⟩ ⟨53, 40⟩ ⟨117, 40⟩ ⟨179839959, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2564327775350562106⟩ ⟨75471, 100000⟩ ⟨1, 1⟩ supCol3N5S27G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S27G0B0_bds supCol3N5Sl21_a0_eq supCol3N5Sl21_endN_eq supCol3N5Sl21_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨209, 160⟩ ⟨53, 40⟩ ⟨117, 40⟩ supCol3N5S27G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2838317071083599834⟩, ⟨false, 2838317071083599834⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S27G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S27G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨209, 160⟩ ⟨53, 40⟩ ⟨117, 40⟩ supCol3N5S27G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2838317071083599834⟩, ⟨false, 2838317071083599834⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S27G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S27G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨209, 160⟩ ⟨53, 40⟩ ⟨117, 40⟩ supCol3N5S27G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2838317071083599834⟩, ⟨false, 2838317071083599834⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S27G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨209, 160⟩ ⟨53, 40⟩ ⟨117, 40⟩ supCol3N5S27G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2838317071083599834⟩, ⟨false, 2838317071083599834⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S27G0B0.highPanels)) (congrArg₂ List.append supCol3N5S27G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨209, 160⟩ ⟨53, 40⟩ ⟨117, 40⟩ supCol3N5S27G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2838317071083599834⟩, ⟨false, 2838317071083599834⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S27G0B0.highPanels)) (congrArg₂ List.append supCol3N5S27G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨209, 160⟩ ⟨53, 40⟩ ⟨117, 40⟩ supCol3N5S27G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2838317071083599834⟩, ⟨false, 2838317071083599834⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S27G0B0.highPanels))) = []))))))
    supCol3N5S27G0B0_fin

private theorem supCol3N5S27G0_ok :
    checkSupportHGroupSpec [5] ⟨209, 160⟩ ⟨53, 40⟩ ⟨117, 40⟩ ⟨179839959, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2564327775350562106⟩ supCol3N5S27G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S27G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S27G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S27G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip27_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip27 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip27_head supCol3N5Strip27_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S27G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S27G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip28_dbase :
    computeStripDBaseHi supCol3N5Strip28.rhoLo supCol3N5Strip28.rhoHi supCol3N5Strip28.R
      supCol3N5Strip28.bRhoHiHi supCol3N5Strip28.bRhoLoHi supCol3N5Strip28.sRhoLo = some ⟨false, 2579748161579518427⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip28_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip28 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S28G0_head :
    checkSupportHGroupHeader ⟨43, 32⟩ supCol3N5S28G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S28G0B0_bds :
    computeSubcellBounds ⟨53, 40⟩ ⟨43, 32⟩ ⟨117, 40⟩ ⟨55864053, 62500000⟩ ⟨false, 2579748161579518427⟩
      ⟨37209, 50000⟩ ⟨1, 1⟩ supCol3N5S28G0B0 =
      some (⟨⟨false, 2579748161579518427⟩, ⟨false, 2579748161579518427⟩⟩, ⟨⟨false, 2935551430688027880⟩, ⟨false, 2935551430688027880⟩⟩, ⟨⟨false, 32241488422268251⟩, ⟨false, 32241488422268251⟩⟩, ⟨⟨false, 192800169456786912⟩, ⟨false, 192800169456786912⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S28G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨53, 40⟩ ⟨43, 32⟩ ⟨117, 40⟩ supCol3N5S28G0B0.c
      ⟨⟨false, 2579748161579518427⟩, ⟨false, 2579748161579518427⟩⟩ ⟨⟨false, 2935551430688027880⟩, ⟨false, 2935551430688027880⟩⟩ ⟨⟨false, 32241488422268251⟩, ⟨false, 32241488422268251⟩⟩ ⟨⟨false, 192800169456786912⟩, ⟨false, 192800169456786912⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S28G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 32335556452847404⟩, ⟨false, 195596505248886956⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S28G0B0_low1 :
    evalSupportLowChunk16 [5] ⟨53, 40⟩ ⟨43, 32⟩ ⟨117, 40⟩ supCol3N5S28G0B0.c
      ⟨⟨false, 2579748161579518427⟩, ⟨false, 2579748161579518427⟩⟩ ⟨⟨false, 2935551430688027880⟩, ⟨false, 2935551430688027880⟩⟩ ⟨⟨false, 32241488422268251⟩, ⟨false, 32241488422268251⟩⟩ ⟨⟨false, 192800169456786912⟩, ⟨false, 192800169456786912⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S28G0B0.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 5833270138427399⟩, ⟨false, 3775061369219978⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S28G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨53, 40⟩ ⟨43, 32⟩ ⟨117, 40⟩ supCol3N5S28G0B0.c
      ⟨⟨false, 2579748161579518427⟩, ⟨false, 2579748161579518427⟩⟩ ⟨⟨false, 2935551430688027880⟩, ⟨false, 2935551430688027880⟩⟩ ⟨⟨false, 32241488422268251⟩, ⟨false, 32241488422268251⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S28G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨171, 256⟩, [⟨false, 10677839180499343⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S28G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨53, 40⟩ ⟨43, 32⟩ ⟨117, 40⟩ supCol3N5S28G0B0.c
      ⟨⟨false, 2579748161579518427⟩, ⟨false, 2579748161579518427⟩⟩ ⟨⟨false, 2935551430688027880⟩, ⟨false, 2935551430688027880⟩⟩ ⟨⟨false, 32241488422268251⟩, ⟨false, 32241488422268251⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S28G0B0.highPanels =
      [some ⟨⟨171, 256⟩, ⟨1023, 1024⟩, [⟨false, 25679124755574283⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S28G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨53, 40⟩ ⟨43, 32⟩ ⟨117, 40⟩ ⟨55864053, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨37209, 50000⟩ ⟨1, 1⟩ supCol3N5S28G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 32335556452847404⟩, ⟨false, 195596505248886956⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 5833270138427399⟩, ⟨false, 3775061369219978⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨171, 256⟩, [⟨false, 10677839180499343⟩]⟩,
      some ⟨⟨171, 256⟩, ⟨1023, 1024⟩, [⟨false, 25679124755574283⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S28G0B0_ok :
    checkSupportSubcellSpec [5] ⟨53, 40⟩ ⟨43, 32⟩ ⟨117, 40⟩ ⟨55864053, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2579748161579518427⟩ ⟨37209, 50000⟩ ⟨1, 1⟩ supCol3N5S28G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S28G0B0_bds supCol3N5Sl21_a0_eq supCol3N5Sl21_endN_eq supCol3N5Sl21_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨53, 40⟩ ⟨43, 32⟩ ⟨117, 40⟩ supCol3N5S28G0B0.c ⟨⟨false, 2579748161579518427⟩, ⟨false, 2579748161579518427⟩⟩ ⟨⟨false, 2935551430688027880⟩, ⟨false, 2935551430688027880⟩⟩ ⟨⟨false, 32241488422268251⟩, ⟨false, 32241488422268251⟩⟩ ⟨⟨false, 192800169456786912⟩, ⟨false, 192800169456786912⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S28G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S28G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨53, 40⟩ ⟨43, 32⟩ ⟨117, 40⟩ supCol3N5S28G0B0.c ⟨⟨false, 2579748161579518427⟩, ⟨false, 2579748161579518427⟩⟩ ⟨⟨false, 2935551430688027880⟩, ⟨false, 2935551430688027880⟩⟩ ⟨⟨false, 32241488422268251⟩, ⟨false, 32241488422268251⟩⟩ ⟨⟨false, 192800169456786912⟩, ⟨false, 192800169456786912⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S28G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S28G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨53, 40⟩ ⟨43, 32⟩ ⟨117, 40⟩ supCol3N5S28G0B0.c ⟨⟨false, 2579748161579518427⟩, ⟨false, 2579748161579518427⟩⟩ ⟨⟨false, 2935551430688027880⟩, ⟨false, 2935551430688027880⟩⟩ ⟨⟨false, 32241488422268251⟩, ⟨false, 32241488422268251⟩⟩ ⟨⟨false, 192800169456786912⟩, ⟨false, 192800169456786912⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S28G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨53, 40⟩ ⟨43, 32⟩ ⟨117, 40⟩ supCol3N5S28G0B0.c ⟨⟨false, 2579748161579518427⟩, ⟨false, 2579748161579518427⟩⟩ ⟨⟨false, 2935551430688027880⟩, ⟨false, 2935551430688027880⟩⟩ ⟨⟨false, 32241488422268251⟩, ⟨false, 32241488422268251⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S28G0B0.highPanels)) (congrArg₂ List.append supCol3N5S28G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨53, 40⟩ ⟨43, 32⟩ ⟨117, 40⟩ supCol3N5S28G0B0.c ⟨⟨false, 2579748161579518427⟩, ⟨false, 2579748161579518427⟩⟩ ⟨⟨false, 2935551430688027880⟩, ⟨false, 2935551430688027880⟩⟩ ⟨⟨false, 32241488422268251⟩, ⟨false, 32241488422268251⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S28G0B0.highPanels)) (congrArg₂ List.append supCol3N5S28G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨53, 40⟩ ⟨43, 32⟩ ⟨117, 40⟩ supCol3N5S28G0B0.c ⟨⟨false, 2579748161579518427⟩, ⟨false, 2579748161579518427⟩⟩ ⟨⟨false, 2935551430688027880⟩, ⟨false, 2935551430688027880⟩⟩ ⟨⟨false, 32241488422268251⟩, ⟨false, 32241488422268251⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S28G0B0.highPanels))) = []))))))
    supCol3N5S28G0B0_fin

private theorem supCol3N5S28G0_ok :
    checkSupportHGroupSpec [5] ⟨53, 40⟩ ⟨43, 32⟩ ⟨117, 40⟩ ⟨55864053, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2579748161579518427⟩ supCol3N5S28G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S28G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S28G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S28G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip28_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip28 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip28_head supCol3N5Strip28_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S28G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S28G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip29_dbase :
    computeStripDBaseHi supCol3N5Strip29.rhoLo supCol3N5Strip29.rhoHi supCol3N5Strip29.R
      supCol3N5Strip29.bRhoHiHi supCol3N5Strip29.bRhoLoHi supCol3N5Strip29.sRhoLo = some ⟨false, 2595221349307542734⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip29_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip29 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S29G0_head :
    checkSupportHGroupHeader ⟨109, 80⟩ supCol3N5S29G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S29G0B0_bds :
    computeSubcellBounds ⟨43, 32⟩ ⟨109, 80⟩ ⟨117, 40⟩ ⟨888495699, 1000000000⟩ ⟨false, 2595221349307542734⟩
      ⟨36697, 50000⟩ ⟨1, 1⟩ supCol3N5S29G0B0 =
      some (⟨⟨false, 2595221349307542734⟩, ⟨false, 2595221349307542734⟩⟩, ⟨⟨false, 3032785790292455930⟩, ⟨false, 3032785790292455930⟩⟩, ⟨⟨false, 34170724474230803⟩, ⟨false, 34170724474230803⟩⟩, ⟨⟨false, 198484667101356188⟩, ⟨false, 198484667101356188⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S29G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨43, 32⟩ ⟨109, 80⟩ ⟨117, 40⟩ supCol3N5S29G0B0.c
      ⟨⟨false, 2595221349307542734⟩, ⟨false, 2595221349307542734⟩⟩ ⟨⟨false, 3032785790292455930⟩, ⟨false, 3032785790292455930⟩⟩ ⟨⟨false, 34170724474230803⟩, ⟨false, 34170724474230803⟩⟩ ⟨⟨false, 198484667101356188⟩, ⟨false, 198484667101356188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S29G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 39955498295231399⟩, ⟨false, 200864587136767101⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S29G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨43, 32⟩ ⟨109, 80⟩ ⟨117, 40⟩ supCol3N5S29G0B0.c
      ⟨⟨false, 2595221349307542734⟩, ⟨false, 2595221349307542734⟩⟩ ⟨⟨false, 3032785790292455930⟩, ⟨false, 3032785790292455930⟩⟩ ⟨⟨false, 34170724474230803⟩, ⟨false, 34170724474230803⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S29G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨345, 512⟩, [⟨false, 11778310197595196⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S29G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨43, 32⟩ ⟨109, 80⟩ ⟨117, 40⟩ supCol3N5S29G0B0.c
      ⟨⟨false, 2595221349307542734⟩, ⟨false, 2595221349307542734⟩⟩ ⟨⟨false, 3032785790292455930⟩, ⟨false, 3032785790292455930⟩⟩ ⟨⟨false, 34170724474230803⟩, ⟨false, 34170724474230803⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S29G0B0.highPanels =
      [some ⟨⟨345, 512⟩, ⟨1023, 1024⟩, [⟨false, 25279174943040394⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S29G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨43, 32⟩ ⟨109, 80⟩ ⟨117, 40⟩ ⟨888495699, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨36697, 50000⟩ ⟨1, 1⟩ supCol3N5S29G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 39955498295231399⟩, ⟨false, 200864587136767101⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨345, 512⟩, [⟨false, 11778310197595196⟩]⟩,
      some ⟨⟨345, 512⟩, ⟨1023, 1024⟩, [⟨false, 25279174943040394⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S29G0B0_ok :
    checkSupportSubcellSpec [5] ⟨43, 32⟩ ⟨109, 80⟩ ⟨117, 40⟩ ⟨888495699, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2595221349307542734⟩ ⟨36697, 50000⟩ ⟨1, 1⟩ supCol3N5S29G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S29G0B0_bds supCol3N5Sl21_a0_eq supCol3N5Sl21_endN_eq supCol3N5Sl21_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨43, 32⟩ ⟨109, 80⟩ ⟨117, 40⟩ supCol3N5S29G0B0.c ⟨⟨false, 2595221349307542734⟩, ⟨false, 2595221349307542734⟩⟩ ⟨⟨false, 3032785790292455930⟩, ⟨false, 3032785790292455930⟩⟩ ⟨⟨false, 34170724474230803⟩, ⟨false, 34170724474230803⟩⟩ ⟨⟨false, 198484667101356188⟩, ⟨false, 198484667101356188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S29G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S29G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨43, 32⟩ ⟨109, 80⟩ ⟨117, 40⟩ supCol3N5S29G0B0.c ⟨⟨false, 2595221349307542734⟩, ⟨false, 2595221349307542734⟩⟩ ⟨⟨false, 3032785790292455930⟩, ⟨false, 3032785790292455930⟩⟩ ⟨⟨false, 34170724474230803⟩, ⟨false, 34170724474230803⟩⟩ ⟨⟨false, 198484667101356188⟩, ⟨false, 198484667101356188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S29G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨43, 32⟩ ⟨109, 80⟩ ⟨117, 40⟩ supCol3N5S29G0B0.c ⟨⟨false, 2595221349307542734⟩, ⟨false, 2595221349307542734⟩⟩ ⟨⟨false, 3032785790292455930⟩, ⟨false, 3032785790292455930⟩⟩ ⟨⟨false, 34170724474230803⟩, ⟨false, 34170724474230803⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S29G0B0.highPanels)) (congrArg₂ List.append supCol3N5S29G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨43, 32⟩ ⟨109, 80⟩ ⟨117, 40⟩ supCol3N5S29G0B0.c ⟨⟨false, 2595221349307542734⟩, ⟨false, 2595221349307542734⟩⟩ ⟨⟨false, 3032785790292455930⟩, ⟨false, 3032785790292455930⟩⟩ ⟨⟨false, 34170724474230803⟩, ⟨false, 34170724474230803⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S29G0B0.highPanels)) (congrArg₂ List.append supCol3N5S29G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨43, 32⟩ ⟨109, 80⟩ ⟨117, 40⟩ supCol3N5S29G0B0.c ⟨⟨false, 2595221349307542734⟩, ⟨false, 2595221349307542734⟩⟩ ⟨⟨false, 3032785790292455930⟩, ⟨false, 3032785790292455930⟩⟩ ⟨⟨false, 34170724474230803⟩, ⟨false, 34170724474230803⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S29G0B0.highPanels))) = []))))))
    supCol3N5S29G0B0_fin

private theorem supCol3N5S29G0_ok :
    checkSupportHGroupSpec [5] ⟨43, 32⟩ ⟨109, 80⟩ ⟨117, 40⟩ ⟨888495699, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2595221349307542734⟩ supCol3N5S29G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S29G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S29G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S29G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip29_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip29 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip29_head supCol3N5Strip29_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S29G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S29G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip30_dbase :
    computeStripDBaseHi supCol3N5Strip30.rhoLo supCol3N5Strip30.rhoHi supCol3N5Strip30.R
      supCol3N5Strip30.bRhoHiHi supCol3N5Strip30.bRhoLoHi supCol3N5Strip30.sRhoLo = some ⟨false, 2626324501335630797⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip30_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip30 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S30G0_head :
    checkSupportHGroupHeader ⟨7, 5⟩ supCol3N5S30G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S30G0B0_bds :
    computeSubcellBounds ⟨109, 80⟩ ⟨7, 5⟩ ⟨117, 40⟩ ⟨877973383, 1000000000⟩ ⟨false, 2626324501335630797⟩
      ⟨17857, 25000⟩ ⟨1, 1⟩ supCol3N5S30G0B0 =
      some (⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩, ⟨⟨false, 3227254509501312030⟩, ⟨false, 3227254509501312030⟩⟩, ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩, ⟨⟨false, 209541059612176342⟩, ⟨false, 209541059612176342⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S30G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨109, 80⟩ ⟨7, 5⟩ ⟨117, 40⟩ supCol3N5S30G0B0.c
      ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3227254509501312030⟩, ⟨false, 3227254509501312030⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 209541059612176342⟩, ⟨false, 209541059612176342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S30G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 23560054227558215⟩, ⟨false, 187474421558580703⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S30G0B0_low1 :
    evalSupportLowChunk16 [5] ⟨109, 80⟩ ⟨7, 5⟩ ⟨117, 40⟩ supCol3N5S30G0B0.c
      ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3227254509501312030⟩, ⟨false, 3227254509501312030⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 209541059612176342⟩, ⟨false, 209541059612176342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S30G0B0.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 17253491529655343⟩, ⟨false, 15228825051451865⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S30G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨109, 80⟩ ⟨7, 5⟩ ⟨117, 40⟩ supCol3N5S30G0B0.c
      ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3227254509501312030⟩, ⟨false, 3227254509501312030⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S30G0B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨175, 256⟩, [⟨false, 13054338537567815⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S30G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨109, 80⟩ ⟨7, 5⟩ ⟨117, 40⟩ supCol3N5S30G0B0.c
      ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3227254509501312030⟩, ⟨false, 3227254509501312030⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S30G0B0.highPanels =
      [some ⟨⟨175, 256⟩, ⟨1023, 1024⟩, [⟨false, 25734684572077681⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S30G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨109, 80⟩ ⟨7, 5⟩ ⟨117, 40⟩ ⟨877973383, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨17857, 25000⟩ ⟨1, 1⟩ supCol3N5S30G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 23560054227558215⟩, ⟨false, 187474421558580703⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 17253491529655343⟩, ⟨false, 15228825051451865⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨175, 256⟩, [⟨false, 13054338537567815⟩]⟩,
      some ⟨⟨175, 256⟩, ⟨1023, 1024⟩, [⟨false, 25734684572077681⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S30G0B0_ok :
    checkSupportSubcellSpec [5] ⟨109, 80⟩ ⟨7, 5⟩ ⟨117, 40⟩ ⟨877973383, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2626324501335630797⟩ ⟨17857, 25000⟩ ⟨1, 1⟩ supCol3N5S30G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S30G0B0_bds supCol3N5Sl21_a0_eq supCol3N5Sl21_endN_eq supCol3N5Sl21_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨109, 80⟩ ⟨7, 5⟩ ⟨117, 40⟩ supCol3N5S30G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3227254509501312030⟩, ⟨false, 3227254509501312030⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 209541059612176342⟩, ⟨false, 209541059612176342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S30G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S30G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨109, 80⟩ ⟨7, 5⟩ ⟨117, 40⟩ supCol3N5S30G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3227254509501312030⟩, ⟨false, 3227254509501312030⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 209541059612176342⟩, ⟨false, 209541059612176342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S30G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S30G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨109, 80⟩ ⟨7, 5⟩ ⟨117, 40⟩ supCol3N5S30G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3227254509501312030⟩, ⟨false, 3227254509501312030⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 209541059612176342⟩, ⟨false, 209541059612176342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S30G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨109, 80⟩ ⟨7, 5⟩ ⟨117, 40⟩ supCol3N5S30G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3227254509501312030⟩, ⟨false, 3227254509501312030⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S30G0B0.highPanels)) (congrArg₂ List.append supCol3N5S30G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨109, 80⟩ ⟨7, 5⟩ ⟨117, 40⟩ supCol3N5S30G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3227254509501312030⟩, ⟨false, 3227254509501312030⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S30G0B0.highPanels)) (congrArg₂ List.append supCol3N5S30G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨109, 80⟩ ⟨7, 5⟩ ⟨117, 40⟩ supCol3N5S30G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3227254509501312030⟩, ⟨false, 3227254509501312030⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S30G0B0.highPanels))) = []))))))
    supCol3N5S30G0B0_fin

private theorem supCol3N5S30G0_ok :
    checkSupportHGroupSpec [5] ⟨109, 80⟩ ⟨7, 5⟩ ⟨117, 40⟩ ⟨877973383, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2626324501335630797⟩ supCol3N5S30G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S30G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S30G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S30G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip30_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip30 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip30_head supCol3N5Strip30_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S30G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S30G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip31_dbase :
    computeStripDBaseHi supCol3N5Strip31.rhoLo supCol3N5Strip31.rhoHi supCol3N5Strip31.R
      supCol3N5Strip31.bRhoHiHi supCol3N5Strip31.bRhoLoHi supCol3N5Strip31.sRhoLo = some ⟨false, 2647174758163816811⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip31_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip31 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S31G0_head :
    checkSupportHGroupHeader ⟨57, 40⟩ supCol3N5S31G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S31G0B0_bds :
    computeSubcellBounds ⟨7, 5⟩ ⟨57, 40⟩ ⟨25, 8⟩ ⟨435529049, 500000000⟩ ⟨false, 2647174758163816811⟩
      ⟨2807, 4000⟩ ⟨1, 1⟩ supCol3N5S31G0B0 =
      some (⟨⟨false, 2647174758163816811⟩, ⟨false, 2647174758163816811⟩⟩, ⟨⟨false, 3452925363958846774⟩, ⟨false, 3452925363958846774⟩⟩, ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩, ⟨⟨false, 216706548361780745⟩, ⟨false, 216706548361780745⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S31G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨7, 5⟩ ⟨57, 40⟩ ⟨25, 8⟩ supCol3N5S31G0B0.c
      ⟨⟨false, 2647174758163816811⟩, ⟨false, 2647174758163816811⟩⟩ ⟨⟨false, 3452925363958846774⟩, ⟨false, 3452925363958846774⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 216706548361780745⟩, ⟨false, 216706548361780745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S31G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 45372764199414777⟩, ⟨false, 204391808308837715⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S31G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨7, 5⟩ ⟨57, 40⟩ ⟨25, 8⟩ supCol3N5S31G0B0.c
      ⟨⟨false, 2647174758163816811⟩, ⟨false, 2647174758163816811⟩⟩ ⟨⟨false, 3452925363958846774⟩, ⟨false, 3452925363958846774⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S31G0B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨2101, 3072⟩, [⟨false, 14214796345070599⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S31G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨7, 5⟩ ⟨57, 40⟩ ⟨25, 8⟩ supCol3N5S31G0B0.c
      ⟨⟨false, 2647174758163816811⟩, ⟨false, 2647174758163816811⟩⟩ ⟨⟨false, 3452925363958846774⟩, ⟨false, 3452925363958846774⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S31G0B0.highPanels =
      [some ⟨⟨2101, 3072⟩, ⟨1023, 1024⟩, [⟨false, 25900715670854568⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S31G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨7, 5⟩ ⟨57, 40⟩ ⟨25, 8⟩ ⟨435529049, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2807, 4000⟩ ⟨1, 1⟩ supCol3N5S31G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 45372764199414777⟩, ⟨false, 204391808308837715⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨2101, 3072⟩, [⟨false, 14214796345070599⟩]⟩,
      some ⟨⟨2101, 3072⟩, ⟨1023, 1024⟩, [⟨false, 25900715670854568⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S31G0B0_ok :
    checkSupportSubcellSpec [5] ⟨7, 5⟩ ⟨57, 40⟩ ⟨25, 8⟩ ⟨435529049, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2647174758163816811⟩ ⟨2807, 4000⟩ ⟨1, 1⟩ supCol3N5S31G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S31G0B0_bds supCol3N5Sl21_a0_eq supCol3N5Sl21_endN_eq supCol3N5Sl21_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨7, 5⟩ ⟨57, 40⟩ ⟨25, 8⟩ supCol3N5S31G0B0.c ⟨⟨false, 2647174758163816811⟩, ⟨false, 2647174758163816811⟩⟩ ⟨⟨false, 3452925363958846774⟩, ⟨false, 3452925363958846774⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 216706548361780745⟩, ⟨false, 216706548361780745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S31G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S31G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨7, 5⟩ ⟨57, 40⟩ ⟨25, 8⟩ supCol3N5S31G0B0.c ⟨⟨false, 2647174758163816811⟩, ⟨false, 2647174758163816811⟩⟩ ⟨⟨false, 3452925363958846774⟩, ⟨false, 3452925363958846774⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 216706548361780745⟩, ⟨false, 216706548361780745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S31G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨7, 5⟩ ⟨57, 40⟩ ⟨25, 8⟩ supCol3N5S31G0B0.c ⟨⟨false, 2647174758163816811⟩, ⟨false, 2647174758163816811⟩⟩ ⟨⟨false, 3452925363958846774⟩, ⟨false, 3452925363958846774⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S31G0B0.highPanels)) (congrArg₂ List.append supCol3N5S31G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨7, 5⟩ ⟨57, 40⟩ ⟨25, 8⟩ supCol3N5S31G0B0.c ⟨⟨false, 2647174758163816811⟩, ⟨false, 2647174758163816811⟩⟩ ⟨⟨false, 3452925363958846774⟩, ⟨false, 3452925363958846774⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S31G0B0.highPanels)) (congrArg₂ List.append supCol3N5S31G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨7, 5⟩ ⟨57, 40⟩ ⟨25, 8⟩ supCol3N5S31G0B0.c ⟨⟨false, 2647174758163816811⟩, ⟨false, 2647174758163816811⟩⟩ ⟨⟨false, 3452925363958846774⟩, ⟨false, 3452925363958846774⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S31G0B0.highPanels))) = []))))))
    supCol3N5S31G0B0_fin

private theorem supCol3N5S31G0_ok :
    checkSupportHGroupSpec [5] ⟨7, 5⟩ ⟨57, 40⟩ ⟨25, 8⟩ ⟨435529049, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2647174758163816811⟩ supCol3N5S31G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S31G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S31G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S31G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip31_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip31 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip31_head supCol3N5Strip31_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S31G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S31G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip32_dbase :
    computeStripDBaseHi supCol3N5Strip32.rhoLo supCol3N5Strip32.rhoHi supCol3N5Strip32.R
      supCol3N5Strip32.bRhoHiHi supCol3N5Strip32.bRhoLoHi supCol3N5Strip32.sRhoLo = some ⟨false, 2668115742996886357⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip32_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip32 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S32G0_head :
    checkSupportHGroupHeader ⟨29, 20⟩ supCol3N5S32G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S32G0B0_bds :
    computeSubcellBounds ⟨57, 40⟩ ⟨29, 20⟩ ⟨25, 8⟩ ⟨864221507, 1000000000⟩ ⟨false, 2668115742996886357⟩
      ⟨13793, 20000⟩ ⟨1, 1⟩ supCol3N5S32G0B0 =
      some (⟨⟨false, 2668115742996886357⟩, ⟨false, 2668115742996886357⟩⟩, ⟨⟨false, 3588219708626611470⟩, ⟨false, 3588219708626611470⟩⟩, ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩, ⟨⟨false, 223726620952714567⟩, ⟨false, 223726620952714567⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S32G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨57, 40⟩ ⟨29, 20⟩ ⟨25, 8⟩ supCol3N5S32G0B0.c
      ⟨⟨false, 2668115742996886357⟩, ⟨false, 2668115742996886357⟩⟩ ⟨⟨false, 3588219708626611470⟩, ⟨false, 3588219708626611470⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 223726620952714567⟩, ⟨false, 223726620952714567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S32G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 46466599735867165⟩, ⟨false, 205840713599711690⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S32G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨57, 40⟩ ⟨29, 20⟩ ⟨25, 8⟩ supCol3N5S32G0B0.c
      ⟨⟨false, 2668115742996886357⟩, ⟨false, 2668115742996886357⟩⟩ ⟨⟨false, 3588219708626611470⟩, ⟨false, 3588219708626611470⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S32G0B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨2117, 3072⟩, [⟨false, 16153823727077416⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S32G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨57, 40⟩ ⟨29, 20⟩ ⟨25, 8⟩ supCol3N5S32G0B0.c
      ⟨⟨false, 2668115742996886357⟩, ⟨false, 2668115742996886357⟩⟩ ⟨⟨false, 3588219708626611470⟩, ⟨false, 3588219708626611470⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S32G0B0.highPanels =
      [some ⟨⟨2117, 3072⟩, ⟨1023, 1024⟩, [⟨false, 25753625463267807⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S32G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨57, 40⟩ ⟨29, 20⟩ ⟨25, 8⟩ ⟨864221507, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨13793, 20000⟩ ⟨1, 1⟩ supCol3N5S32G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 46466599735867165⟩, ⟨false, 205840713599711690⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨2117, 3072⟩, [⟨false, 16153823727077416⟩]⟩,
      some ⟨⟨2117, 3072⟩, ⟨1023, 1024⟩, [⟨false, 25753625463267807⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S32G0B0_ok :
    checkSupportSubcellSpec [5] ⟨57, 40⟩ ⟨29, 20⟩ ⟨25, 8⟩ ⟨864221507, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2668115742996886357⟩ ⟨13793, 20000⟩ ⟨1, 1⟩ supCol3N5S32G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S32G0B0_bds supCol3N5Sl21_a0_eq supCol3N5Sl21_endN_eq supCol3N5Sl21_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨57, 40⟩ ⟨29, 20⟩ ⟨25, 8⟩ supCol3N5S32G0B0.c ⟨⟨false, 2668115742996886357⟩, ⟨false, 2668115742996886357⟩⟩ ⟨⟨false, 3588219708626611470⟩, ⟨false, 3588219708626611470⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 223726620952714567⟩, ⟨false, 223726620952714567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S32G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S32G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨57, 40⟩ ⟨29, 20⟩ ⟨25, 8⟩ supCol3N5S32G0B0.c ⟨⟨false, 2668115742996886357⟩, ⟨false, 2668115742996886357⟩⟩ ⟨⟨false, 3588219708626611470⟩, ⟨false, 3588219708626611470⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 223726620952714567⟩, ⟨false, 223726620952714567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S32G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨57, 40⟩ ⟨29, 20⟩ ⟨25, 8⟩ supCol3N5S32G0B0.c ⟨⟨false, 2668115742996886357⟩, ⟨false, 2668115742996886357⟩⟩ ⟨⟨false, 3588219708626611470⟩, ⟨false, 3588219708626611470⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S32G0B0.highPanels)) (congrArg₂ List.append supCol3N5S32G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨57, 40⟩ ⟨29, 20⟩ ⟨25, 8⟩ supCol3N5S32G0B0.c ⟨⟨false, 2668115742996886357⟩, ⟨false, 2668115742996886357⟩⟩ ⟨⟨false, 3588219708626611470⟩, ⟨false, 3588219708626611470⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S32G0B0.highPanels)) (congrArg₂ List.append supCol3N5S32G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨57, 40⟩ ⟨29, 20⟩ ⟨25, 8⟩ supCol3N5S32G0B0.c ⟨⟨false, 2668115742996886357⟩, ⟨false, 2668115742996886357⟩⟩ ⟨⟨false, 3588219708626611470⟩, ⟨false, 3588219708626611470⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S32G0B0.highPanels))) = []))))))
    supCol3N5S32G0B0_fin

private theorem supCol3N5S32G0_ok :
    checkSupportHGroupSpec [5] ⟨57, 40⟩ ⟨29, 20⟩ ⟨25, 8⟩ ⟨864221507, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2668115742996886357⟩ supCol3N5S32G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S32G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S32G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S32G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip32_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip32 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip32_head supCol3N5Strip32_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S32G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S32G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip33_dbase :
    computeStripDBaseHi supCol3N5Strip33.rhoLo supCol3N5Strip33.rhoHi supCol3N5Strip33.R
      supCol3N5Strip33.bRhoHiHi supCol3N5Strip33.bRhoLoHi supCol3N5Strip33.sRhoLo = some ⟨false, 2710266036696478618⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip33_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip33 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S33G0_head :
    checkSupportHGroupHeader ⟨3, 2⟩ supCol3N5S33G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S33G0B0_bds :
    computeSubcellBounds ⟨29, 20⟩ ⟨3, 2⟩ ⟨25, 8⟩ ⟨850781059, 1000000000⟩ ⟨false, 2710266036696478618⟩
      ⟨33333, 50000⟩ ⟨1, 1⟩ supCol3N5S33G0B0 =
      some (⟨⟨false, 2710266036696478618⟩, ⟨false, 2710266036696478618⟩⟩, ⟨⟨false, 3858808397962140854⟩, ⟨false, 3858808397962140854⟩⟩, ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩, ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S33G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨29, 20⟩ ⟨3, 2⟩ ⟨25, 8⟩ supCol3N5S33G0B0.c
      ⟨⟨false, 2710266036696478618⟩, ⟨false, 2710266036696478618⟩⟩ ⟨⟨false, 3858808397962140854⟩, ⟨false, 3858808397962140854⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S33G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7979, 25600⟩, [(⟨false, 34653598298895850⟩, ⟨false, 204821287907234185⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S33G0B0_low1 :
    evalSupportLowChunk16 [5] ⟨29, 20⟩ ⟨3, 2⟩ ⟨25, 8⟩ supCol3N5S33G0B0.c
      ⟨⟨false, 2710266036696478618⟩, ⟨false, 2710266036696478618⟩⟩ ⟨⟨false, 3858808397962140854⟩, ⟨false, 3858808397962140854⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S33G0B0.lowPanels =
      [some ⟨⟨7979, 25600⟩, ⟨19, 50⟩, [(⟨false, 11584467936089470⟩, ⟨false, 7526796932412358⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S33G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨29, 20⟩ ⟨3, 2⟩ ⟨25, 8⟩ supCol3N5S33G0B0.c
      ⟨⟨false, 2710266036696478618⟩, ⟨false, 2710266036696478618⟩⟩ ⟨⟨false, 3858808397962140854⟩, ⟨false, 3858808397962140854⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S33G0B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨3099, 4096⟩, [⟨false, 22068377539682758⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S33G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨29, 20⟩ ⟨3, 2⟩ ⟨25, 8⟩ supCol3N5S33G0B0.c
      ⟨⟨false, 2710266036696478618⟩, ⟨false, 2710266036696478618⟩⟩ ⟨⟨false, 3858808397962140854⟩, ⟨false, 3858808397962140854⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S33G0B0.highPanels =
      [some ⟨⟨3099, 4096⟩, ⟨1023, 1024⟩, [⟨false, 18891028267491616⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S33G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨29, 20⟩ ⟨3, 2⟩ ⟨25, 8⟩ ⟨850781059, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨33333, 50000⟩ ⟨1, 1⟩ supCol3N5S33G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7979, 25600⟩, [(⟨false, 34653598298895850⟩, ⟨false, 204821287907234185⟩)]⟩,
      some ⟨⟨7979, 25600⟩, ⟨19, 50⟩, [(⟨false, 11584467936089470⟩, ⟨false, 7526796932412358⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨3099, 4096⟩, [⟨false, 22068377539682758⟩]⟩,
      some ⟨⟨3099, 4096⟩, ⟨1023, 1024⟩, [⟨false, 18891028267491616⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S33G0B0_ok :
    checkSupportSubcellSpec [5] ⟨29, 20⟩ ⟨3, 2⟩ ⟨25, 8⟩ ⟨850781059, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2710266036696478618⟩ ⟨33333, 50000⟩ ⟨1, 1⟩ supCol3N5S33G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S33G0B0_bds supCol3N5Sl21_a0_eq supCol3N5Sl21_endN_eq supCol3N5Sl21_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨29, 20⟩ ⟨3, 2⟩ ⟨25, 8⟩ supCol3N5S33G0B0.c ⟨⟨false, 2710266036696478618⟩, ⟨false, 2710266036696478618⟩⟩ ⟨⟨false, 3858808397962140854⟩, ⟨false, 3858808397962140854⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S33G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S33G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨29, 20⟩ ⟨3, 2⟩ ⟨25, 8⟩ supCol3N5S33G0B0.c ⟨⟨false, 2710266036696478618⟩, ⟨false, 2710266036696478618⟩⟩ ⟨⟨false, 3858808397962140854⟩, ⟨false, 3858808397962140854⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S33G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S33G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨29, 20⟩ ⟨3, 2⟩ ⟨25, 8⟩ supCol3N5S33G0B0.c ⟨⟨false, 2710266036696478618⟩, ⟨false, 2710266036696478618⟩⟩ ⟨⟨false, 3858808397962140854⟩, ⟨false, 3858808397962140854⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S33G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨29, 20⟩ ⟨3, 2⟩ ⟨25, 8⟩ supCol3N5S33G0B0.c ⟨⟨false, 2710266036696478618⟩, ⟨false, 2710266036696478618⟩⟩ ⟨⟨false, 3858808397962140854⟩, ⟨false, 3858808397962140854⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S33G0B0.highPanels)) (congrArg₂ List.append supCol3N5S33G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨29, 20⟩ ⟨3, 2⟩ ⟨25, 8⟩ supCol3N5S33G0B0.c ⟨⟨false, 2710266036696478618⟩, ⟨false, 2710266036696478618⟩⟩ ⟨⟨false, 3858808397962140854⟩, ⟨false, 3858808397962140854⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S33G0B0.highPanels)) (congrArg₂ List.append supCol3N5S33G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨29, 20⟩ ⟨3, 2⟩ ⟨25, 8⟩ supCol3N5S33G0B0.c ⟨⟨false, 2710266036696478618⟩, ⟨false, 2710266036696478618⟩⟩ ⟨⟨false, 3858808397962140854⟩, ⟨false, 3858808397962140854⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S33G0B0.highPanels))) = []))))))
    supCol3N5S33G0B0_fin

private theorem supCol3N5S33G0_ok :
    checkSupportHGroupSpec [5] ⟨29, 20⟩ ⟨3, 2⟩ ⟨25, 8⟩ ⟨850781059, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2710266036696478618⟩ supCol3N5S33G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S33G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S33G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S33G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip33_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip33 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip33_head supCol3N5Strip33_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S33G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S33G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip34_dbase :
    computeStripDBaseHi supCol3N5Strip34.rhoLo supCol3N5Strip34.rhoHi supCol3N5Strip34.R
      supCol3N5Strip34.bRhoHiHi supCol3N5Strip34.bRhoLoHi supCol3N5Strip34.sRhoLo = some ⟨false, 2769232938664456193⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip34_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip34 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S34G0_head :
    checkSupportHGroupHeader ⟨31, 20⟩ supCol3N5S34G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S34G0B0_bds :
    computeSubcellBounds ⟨3, 2⟩ ⟨31, 20⟩ ⟨133, 40⟩ ⟨418822671, 500000000⟩ ⟨false, 2769232938664456193⟩
      ⟨16129, 25000⟩ ⟨1, 1⟩ supCol3N5S34G0B0 =
      some (⟨⟨false, 2769232938664456193⟩, ⟨false, 2769232938664456193⟩⟩, ⟨⟨false, 4253931838145748570⟩, ⟨false, 4253931838145748570⟩⟩, ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩, ⟨⟨false, 250600268809047447⟩, ⟨false, 250600268809047447⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S34G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨3, 2⟩ ⟨31, 20⟩ ⟨133, 40⟩ supCol3N5S34G0B0.c
      ⟨⟨false, 2769232938664456193⟩, ⟨false, 2769232938664456193⟩⟩ ⟨⟨false, 4253931838145748570⟩, ⟨false, 4253931838145748570⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 250600268809047447⟩, ⟨false, 250600268809047447⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S34G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1829, 5120⟩, [(⟨false, 45631656224324839⟩, ⟨false, 212083841150925349⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S34G0B0_low1 :
    evalSupportLowChunk16 [5] ⟨3, 2⟩ ⟨31, 20⟩ ⟨133, 40⟩ supCol3N5S34G0B0.c
      ⟨⟨false, 2769232938664456193⟩, ⟨false, 2769232938664456193⟩⟩ ⟨⟨false, 4253931838145748570⟩, ⟨false, 4253931838145748570⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 250600268809047447⟩, ⟨false, 250600268809047447⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S34G0B0.lowPanels =
      [some ⟨⟨1829, 5120⟩, ⟨19, 50⟩, [(⟨false, 3873419279342614⟩, ⟨false, 1902092280715057⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S34G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨3, 2⟩ ⟨31, 20⟩ ⟨133, 40⟩ supCol3N5S34G0B0.c
      ⟨⟨false, 2769232938664456193⟩, ⟨false, 2769232938664456193⟩⟩ ⟨⟨false, 4253931838145748570⟩, ⟨false, 4253931838145748570⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S34G0B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨2351, 3072⟩, [⟨false, 26967696620478570⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S34G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨3, 2⟩ ⟨31, 20⟩ ⟨133, 40⟩ supCol3N5S34G0B0.c
      ⟨⟨false, 2769232938664456193⟩, ⟨false, 2769232938664456193⟩⟩ ⟨⟨false, 4253931838145748570⟩, ⟨false, 4253931838145748570⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S34G0B0.highPanels =
      [some ⟨⟨2351, 3072⟩, ⟨1023, 1024⟩, [⟨false, 19611060970139763⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S34G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨3, 2⟩ ⟨31, 20⟩ ⟨133, 40⟩ ⟨418822671, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨16129, 25000⟩ ⟨1, 1⟩ supCol3N5S34G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1829, 5120⟩, [(⟨false, 45631656224324839⟩, ⟨false, 212083841150925349⟩)]⟩,
      some ⟨⟨1829, 5120⟩, ⟨19, 50⟩, [(⟨false, 3873419279342614⟩, ⟨false, 1902092280715057⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨2351, 3072⟩, [⟨false, 26967696620478570⟩]⟩,
      some ⟨⟨2351, 3072⟩, ⟨1023, 1024⟩, [⟨false, 19611060970139763⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S34G0B0_ok :
    checkSupportSubcellSpec [5] ⟨3, 2⟩ ⟨31, 20⟩ ⟨133, 40⟩ ⟨418822671, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2769232938664456193⟩ ⟨16129, 25000⟩ ⟨1, 1⟩ supCol3N5S34G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S34G0B0_bds supCol3N5Sl21_a0_eq supCol3N5Sl21_endN_eq supCol3N5Sl21_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨3, 2⟩ ⟨31, 20⟩ ⟨133, 40⟩ supCol3N5S34G0B0.c ⟨⟨false, 2769232938664456193⟩, ⟨false, 2769232938664456193⟩⟩ ⟨⟨false, 4253931838145748570⟩, ⟨false, 4253931838145748570⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 250600268809047447⟩, ⟨false, 250600268809047447⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S34G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S34G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨3, 2⟩ ⟨31, 20⟩ ⟨133, 40⟩ supCol3N5S34G0B0.c ⟨⟨false, 2769232938664456193⟩, ⟨false, 2769232938664456193⟩⟩ ⟨⟨false, 4253931838145748570⟩, ⟨false, 4253931838145748570⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 250600268809047447⟩, ⟨false, 250600268809047447⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S34G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S34G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨3, 2⟩ ⟨31, 20⟩ ⟨133, 40⟩ supCol3N5S34G0B0.c ⟨⟨false, 2769232938664456193⟩, ⟨false, 2769232938664456193⟩⟩ ⟨⟨false, 4253931838145748570⟩, ⟨false, 4253931838145748570⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 250600268809047447⟩, ⟨false, 250600268809047447⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S34G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨3, 2⟩ ⟨31, 20⟩ ⟨133, 40⟩ supCol3N5S34G0B0.c ⟨⟨false, 2769232938664456193⟩, ⟨false, 2769232938664456193⟩⟩ ⟨⟨false, 4253931838145748570⟩, ⟨false, 4253931838145748570⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S34G0B0.highPanels)) (congrArg₂ List.append supCol3N5S34G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨3, 2⟩ ⟨31, 20⟩ ⟨133, 40⟩ supCol3N5S34G0B0.c ⟨⟨false, 2769232938664456193⟩, ⟨false, 2769232938664456193⟩⟩ ⟨⟨false, 4253931838145748570⟩, ⟨false, 4253931838145748570⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S34G0B0.highPanels)) (congrArg₂ List.append supCol3N5S34G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨3, 2⟩ ⟨31, 20⟩ ⟨133, 40⟩ supCol3N5S34G0B0.c ⟨⟨false, 2769232938664456193⟩, ⟨false, 2769232938664456193⟩⟩ ⟨⟨false, 4253931838145748570⟩, ⟨false, 4253931838145748570⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S34G0B0.highPanels))) = []))))))
    supCol3N5S34G0B0_fin

private theorem supCol3N5S34G0_ok :
    checkSupportHGroupSpec [5] ⟨3, 2⟩ ⟨31, 20⟩ ⟨133, 40⟩ ⟨418822671, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2769232938664456193⟩ supCol3N5S34G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S34G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S34G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S34G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip34_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip34 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip34_head supCol3N5Strip34_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S34G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S34G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
