module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N8To9Data

/-!
# Bounded-Support Prawitz Cover `8 ≤ n ≤ 9` on `[237/200, 7361/4000]` — Kernel Verification (Slice 01)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N8To9Sl01_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Sl01_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Sl01_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip08_dbase :
    computeStripDBaseHi supCol3N8To9Strip08.rhoLo supCol3N8To9Strip08.rhoHi supCol3N8To9Strip08.R
      supCol3N8To9Strip08.bRhoHiHi supCol3N8To9Strip08.bRhoLoHi supCol3N8To9Strip08.sRhoLo = some ⟨false, 2564327775350562106⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip08_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip08 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S08G0_head :
    checkSupportHGroupHeader ⟨53, 40⟩ supCol3N8To9S08G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S08G0B0_bds :
    computeSubcellBounds ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ ⟨179839959, 200000000⟩ ⟨false, 2564327775350562106⟩
      ⟨75471, 100000⟩ ⟨1, 1⟩ supCol3N8To9S08G0B0 =
      some (⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩, ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩, ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩, ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S08G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N8To9S08G0B0.c
      ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S08G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 30737979082576493⟩, ⟨false, 163145889431156132⟩), (⟨false, 29752372399554416⟩, ⟨false, 155148648965296956⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S08G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N8To9S08G0B0.c
      ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S08G0B0.highPanels =
      [some ⟨⟨8, 25⟩, ⟨5713, 8192⟩, [⟨false, 4111546509235771⟩, ⟨false, 2628211095399324⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S08G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N8To9S08G0B0.c
      ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S08G0B0.highPanels =
      [some ⟨⟨5713, 8192⟩, ⟨1023, 1024⟩, [⟨false, 16044529857084922⟩, ⟨false, 14449219607219484⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S08G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ ⟨179839959, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨75471, 100000⟩ ⟨1, 1⟩ supCol3N8To9S08G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 30737979082576493⟩, ⟨false, 163145889431156132⟩), (⟨false, 29752372399554416⟩, ⟨false, 155148648965296956⟩)]⟩]
      [some ⟨⟨8, 25⟩, ⟨5713, 8192⟩, [⟨false, 4111546509235771⟩, ⟨false, 2628211095399324⟩]⟩,
      some ⟨⟨5713, 8192⟩, ⟨1023, 1024⟩, [⟨false, 16044529857084922⟩, ⟨false, 14449219607219484⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S08G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ ⟨179839959, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2564327775350562106⟩ ⟨75471, 100000⟩ ⟨1, 1⟩ supCol3N8To9S08G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S08G0B0_bds supCol3N8To9Sl01_a0_eq supCol3N8To9Sl01_endN_eq supCol3N8To9Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N8To9S08G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S08G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S08G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N8To9S08G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 186998585197500885⟩, ⟨false, 186998585197500885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N8To9S08G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N8To9S08G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S08G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S08G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N8To9S08G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S08G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S08G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ supCol3N8To9S08G0B0.c ⟨⟨false, 2564327775350562106⟩, ⟨false, 2564327775350562106⟩⟩ ⟨⟨false, 2865833454308448205⟩, ⟨false, 2865833454308448205⟩⟩ ⟨⟨false, 30330313665015253⟩, ⟨false, 30330313665015253⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S08G0B0.highPanels))) = []))))))
    supCol3N8To9S08G0B0_fin

private theorem supCol3N8To9S08G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨13, 10⟩ ⟨53, 40⟩ ⟨3, 1⟩ ⟨179839959, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2564327775350562106⟩ supCol3N8To9S08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S08G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S08G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S08G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip08_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip08 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip08_head supCol3N8To9Strip08_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S08G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S08G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N8To9Strip09_dbase :
    computeStripDBaseHi supCol3N8To9Strip09.rhoLo supCol3N8To9Strip09.rhoHi supCol3N8To9Strip09.R
      supCol3N8To9Strip09.bRhoHiHi supCol3N8To9Strip09.bRhoLoHi supCol3N8To9Strip09.sRhoLo = some ⟨false, 2584900044357243335⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip09_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip09 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S09G0_head :
    checkSupportHGroupHeader ⟨27, 20⟩ supCol3N8To9S09G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S09G0B0_bds :
    computeSubcellBounds ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ ⟨446021697, 500000000⟩ ⟨false, 2584900044357243335⟩
      ⟨37037, 50000⟩ ⟨1, 1⟩ supCol3N8To9S09G0B0 =
      some (⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩, ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩, ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩, ⟨⟨false, 194707490991098794⟩, ⟨false, 194707490991098794⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S09G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N8To9S09G0B0.c
      ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 194707490991098794⟩, ⟨false, 194707490991098794⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S09G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 32499565095313623⟩, ⟨false, 163195135297540049⟩), (⟨false, 31582850970309468⟩, ⟨false, 155208936758563506⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S09G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N8To9S09G0B0.c
      ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S09G0B0.highPanels =
      [some ⟨⟨8, 25⟩, ⟨357, 512⟩, [⟨false, 4727987795390271⟩, ⟨false, 3053470193562106⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S09G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N8To9S09G0B0.c
      ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S09G0B0.highPanels =
      [some ⟨⟨357, 512⟩, ⟨1023, 1024⟩, [⟨false, 17375528599690021⟩, ⟨false, 15738588361097587⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S09G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ ⟨446021697, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨37037, 50000⟩ ⟨1, 1⟩ supCol3N8To9S09G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 32499565095313623⟩, ⟨false, 163195135297540049⟩), (⟨false, 31582850970309468⟩, ⟨false, 155208936758563506⟩)]⟩]
      [some ⟨⟨8, 25⟩, ⟨357, 512⟩, [⟨false, 4727987795390271⟩, ⟨false, 3053470193562106⟩]⟩,
      some ⟨⟨357, 512⟩, ⟨1023, 1024⟩, [⟨false, 17375528599690021⟩, ⟨false, 15738588361097587⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S09G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ ⟨446021697, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2584900044357243335⟩ ⟨37037, 50000⟩ ⟨1, 1⟩ supCol3N8To9S09G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S09G0B0_bds supCol3N8To9Sl01_a0_eq supCol3N8To9Sl01_endN_eq supCol3N8To9Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N8To9S09G0B0.c ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 194707490991098794⟩, ⟨false, 194707490991098794⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S09G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S09G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N8To9S09G0B0.c ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 194707490991098794⟩, ⟨false, 194707490991098794⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N8To9S09G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N8To9S09G0B0.c ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S09G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S09G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N8To9S09G0B0.c ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S09G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S09G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ supCol3N8To9S09G0B0.c ⟨⟨false, 2584900044357243335⟩, ⟨false, 2584900044357243335⟩⟩ ⟨⟨false, 2997595911977802144⟩, ⟨false, 2997595911977802144⟩⟩ ⟨⟨false, 32882556962086239⟩, ⟨false, 32882556962086239⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S09G0B0.highPanels))) = []))))))
    supCol3N8To9S09G0B0_fin

private theorem supCol3N8To9S09G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨53, 40⟩ ⟨27, 20⟩ ⟨3, 1⟩ ⟨446021697, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2584900044357243335⟩ supCol3N8To9S09G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S09G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S09G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S09G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip09_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip09 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip09_head supCol3N8To9Strip09_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S09G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S09G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N8To9Strip10_dbase :
    computeStripDBaseHi supCol3N8To9Strip10.rhoLo supCol3N8To9Strip10.rhoHi supCol3N8To9Strip10.R
      supCol3N8To9Strip10.bRhoHiHi supCol3N8To9Strip10.bRhoLoHi supCol3N8To9Strip10.sRhoLo = some ⟨false, 2605565942119313687⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip10_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip10 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S10G0_head :
    checkSupportHGroupHeader ⟨11, 8⟩ supCol3N8To9S10G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S10G0B0_bds :
    computeSubcellBounds ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ ⟨884968203, 1000000000⟩ ⟨false, 2605565942119313687⟩
      ⟨72727, 100000⟩ ⟨1, 1⟩ supCol3N8To9S10G0B0 =
      some (⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩, ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩, ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩, ⟨⟨false, 202214262812786378⟩, ⟨false, 202214262812786378⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S10G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N8To9S10G0B0.c
      ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 202214262812786378⟩, ⟨false, 202214262812786378⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S10G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 34334040551853818⟩, ⟨false, 164476789713974040⟩), (⟨false, 33534169670668655⟩, ⟨false, 156464329220519494⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S10G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N8To9S10G0B0.c
      ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S10G0B0.highPanels =
      [some ⟨⟨8, 25⟩, ⟨5755, 8192⟩, [⟨false, 5476616711545285⟩, ⟨false, 3580019647545724⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S10G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N8To9S10G0B0.c
      ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S10G0B0.highPanels =
      [some ⟨⟨5755, 8192⟩, ⟨1023, 1024⟩, [⟨false, 17399052547361514⟩, ⟨false, 15778018358836260⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S10G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ ⟨884968203, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨72727, 100000⟩ ⟨1, 1⟩ supCol3N8To9S10G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 34334040551853818⟩, ⟨false, 164476789713974040⟩), (⟨false, 33534169670668655⟩, ⟨false, 156464329220519494⟩)]⟩]
      [some ⟨⟨8, 25⟩, ⟨5755, 8192⟩, [⟨false, 5476616711545285⟩, ⟨false, 3580019647545724⟩]⟩,
      some ⟨⟨5755, 8192⟩, ⟨1023, 1024⟩, [⟨false, 17399052547361514⟩, ⟨false, 15778018358836260⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S10G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ ⟨884968203, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2605565942119313687⟩ ⟨72727, 100000⟩ ⟨1, 1⟩ supCol3N8To9S10G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S10G0B0_bds supCol3N8To9Sl01_a0_eq supCol3N8To9Sl01_endN_eq supCol3N8To9Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N8To9S10G0B0.c ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 202214262812786378⟩, ⟨false, 202214262812786378⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S10G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S10G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N8To9S10G0B0.c ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 202214262812786378⟩, ⟨false, 202214262812786378⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N8To9S10G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N8To9S10G0B0.c ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S10G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S10G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N8To9S10G0B0.c ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S10G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S10G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ supCol3N8To9S10G0B0.c ⟨⟨false, 2605565942119313687⟩, ⟨false, 2605565942119313687⟩⟩ ⟨⟨false, 3129358369647156082⟩, ⟨false, 3129358369647156082⟩⟩ ⟨⟨false, 35466948895937697⟩, ⟨false, 35466948895937697⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S10G0B0.highPanels))) = []))))))
    supCol3N8To9S10G0B0_fin

private theorem supCol3N8To9S10G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨27, 20⟩ ⟨11, 8⟩ ⟨3, 1⟩ ⟨884968203, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2605565942119313687⟩ supCol3N8To9S10G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S10G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S10G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S10G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip10_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip10 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip10_head supCol3N8To9Strip10_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S10G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S10G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N8To9Strip11_dbase :
    computeStripDBaseHi supCol3N8To9Strip11.rhoLo supCol3N8To9Strip11.rhoHi supCol3N8To9Strip11.R
      supCol3N8To9Strip11.bRhoHiHi supCol3N8To9Strip11.bRhoLoHi supCol3N8To9Strip11.sRhoLo = some ⟨false, 2626324501335630797⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip11_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip11 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S11G0_head :
    checkSupportHGroupHeader ⟨7, 5⟩ supCol3N8To9S11G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S11G0B0_bds :
    computeSubcellBounds ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ ⟨877973383, 1000000000⟩ ⟨false, 2626324501335630797⟩
      ⟨17857, 25000⟩ ⟨1, 1⟩ supCol3N8To9S11G0B0 =
      some (⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩, ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩, ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩, ⟨⟨false, 209541059612176342⟩, ⟨false, 209541059612176342⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S11G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N8To9S11G0B0.c
      ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 209541059612176342⟩, ⟨false, 209541059612176342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S11G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 35339888010890958⟩, ⟨false, 165723148387069777⟩), (⟨false, 34559062192509560⟩, ⟨false, 157684672939201978⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S11G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N8To9S11G0B0.c
      ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S11G0B0.highPanels =
      [some ⟨⟨8, 25⟩, ⟨5797, 8192⟩, [⟨false, 6295250355541164⟩, ⟨false, 4164287542846440⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S11G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N8To9S11G0B0.c
      ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S11G0B0.highPanels =
      [some ⟨⟨5797, 8192⟩, ⟨1023, 1024⟩, [⟨false, 17391666505876134⟩, ⟨false, 15789893366828548⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S11G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ ⟨877973383, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨17857, 25000⟩ ⟨1, 1⟩ supCol3N8To9S11G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 35339888010890958⟩, ⟨false, 165723148387069777⟩), (⟨false, 34559062192509560⟩, ⟨false, 157684672939201978⟩)]⟩]
      [some ⟨⟨8, 25⟩, ⟨5797, 8192⟩, [⟨false, 6295250355541164⟩, ⟨false, 4164287542846440⟩]⟩,
      some ⟨⟨5797, 8192⟩, ⟨1023, 1024⟩, [⟨false, 17391666505876134⟩, ⟨false, 15789893366828548⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S11G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ ⟨877973383, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2626324501335630797⟩ ⟨17857, 25000⟩ ⟨1, 1⟩ supCol3N8To9S11G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S11G0B0_bds supCol3N8To9Sl01_a0_eq supCol3N8To9Sl01_endN_eq supCol3N8To9Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N8To9S11G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 209541059612176342⟩, ⟨false, 209541059612176342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S11G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S11G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N8To9S11G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 209541059612176342⟩, ⟨false, 209541059612176342⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N8To9S11G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N8To9S11G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S11G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S11G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N8To9S11G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S11G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S11G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ supCol3N8To9S11G0B0.c ⟨⟨false, 2626324501335630797⟩, ⟨false, 2626324501335630797⟩⟩ ⟨⟨false, 3261120827316510026⟩, ⟨false, 3261120827316510026⟩⟩ ⟨⟨false, 38083647054849879⟩, ⟨false, 38083647054849879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S11G0B0.highPanels))) = []))))))
    supCol3N8To9S11G0B0_fin

private theorem supCol3N8To9S11G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨11, 8⟩ ⟨7, 5⟩ ⟨3, 1⟩ ⟨877973383, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2626324501335630797⟩ supCol3N8To9S11G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S11G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S11G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S11G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip11_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip11 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip11_head supCol3N8To9Strip11_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S11G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S11G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N8To9Strip12_dbase :
    computeStripDBaseHi supCol3N8To9Strip12.rhoLo supCol3N8To9Strip12.rhoHi supCol3N8To9Strip12.R
      supCol3N8To9Strip12.bRhoHiHi supCol3N8To9Strip12.bRhoLoHi supCol3N8To9Strip12.sRhoLo = some ⟨false, 2655322346613132273⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip12_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip12 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S12G0_head :
    checkSupportHGroupHeader ⟨57, 40⟩ supCol3N8To9S12G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S12G0B0_bds :
    computeSubcellBounds ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ ⟨435529049, 500000000⟩ ⟨false, 2655322346613132273⟩
      ⟨2807, 4000⟩ ⟨1, 1⟩ supCol3N8To9S12G0B0 =
      some (⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩, ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩, ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩, ⟨⟨false, 216706548361780745⟩, ⟨false, 216706548361780745⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S12G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N8To9S12G0B0.c
      ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 216706548361780745⟩, ⟨false, 216706548361780745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S12G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨33, 100⟩, [(⟨false, 37706132180449623⟩, ⟨false, 167381506412681538⟩), (⟨false, 36796386392645739⟩, ⟨false, 159204848823854564⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S12G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N8To9S12G0B0.c
      ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S12G0B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨3127, 4608⟩, [⟨false, 5837859707921518⟩, ⟨false, 3835309518780787⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S12G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N8To9S12G0B0.c
      ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S12G0B0.highPanels =
      [some ⟨⟨3127, 4608⟩, ⟨1023, 1024⟩, [⟨false, 18622952376882561⟩, ⟨false, 16809176689414571⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S12G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ ⟨435529049, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2807, 4000⟩ ⟨1, 1⟩ supCol3N8To9S12G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨33, 100⟩, [(⟨false, 37706132180449623⟩, ⟨false, 167381506412681538⟩), (⟨false, 36796386392645739⟩, ⟨false, 159204848823854564⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨3127, 4608⟩, [⟨false, 5837859707921518⟩, ⟨false, 3835309518780787⟩]⟩,
      some ⟨⟨3127, 4608⟩, ⟨1023, 1024⟩, [⟨false, 18622952376882561⟩, ⟨false, 16809176689414571⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S12G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ ⟨435529049, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2655322346613132273⟩ ⟨2807, 4000⟩ ⟨1, 1⟩ supCol3N8To9S12G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S12G0B0_bds supCol3N8To9Sl01_a0_eq supCol3N8To9Sl01_endN_eq supCol3N8To9Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N8To9S12G0B0.c ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 216706548361780745⟩, ⟨false, 216706548361780745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S12G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S12G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N8To9S12G0B0.c ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 216706548361780745⟩, ⟨false, 216706548361780745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N8To9S12G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N8To9S12G0B0.c ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S12G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S12G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N8To9S12G0B0.c ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S12G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S12G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ supCol3N8To9S12G0B0.c ⟨⟨false, 2655322346613132273⟩, ⟨false, 2655322346613132273⟩⟩ ⟨⟨false, 3488989753265639354⟩, ⟨false, 3488989753265639354⟩⟩ ⟨⟨false, 40732806106250089⟩, ⟨false, 40732806106250089⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S12G0B0.highPanels))) = []))))))
    supCol3N8To9S12G0B0_fin

private theorem supCol3N8To9S12G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨7, 5⟩ ⟨57, 40⟩ ⟨16, 5⟩ ⟨435529049, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2655322346613132273⟩ supCol3N8To9S12G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S12G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S12G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S12G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip12_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip12 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip12_head supCol3N8To9Strip12_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S12G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S12G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N8To9Strip13_dbase :
    computeStripDBaseHi supCol3N8To9Strip13.rhoLo supCol3N8To9Strip13.rhoHi supCol3N8To9Strip13.R
      supCol3N8To9Strip13.bRhoHiHi supCol3N8To9Strip13.bRhoLoHi supCol3N8To9Strip13.sRhoLo = some ⟨false, 2676095195799705905⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip13_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip13 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S13G0_head :
    checkSupportHGroupHeader ⟨29, 20⟩ supCol3N8To9S13G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S13G0B0_bds :
    computeSubcellBounds ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ ⟨864221507, 1000000000⟩ ⟨false, 2676095195799705905⟩
      ⟨13793, 20000⟩ ⟨1, 1⟩ supCol3N8To9S13G0B0 =
      some (⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩, ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩, ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩, ⟨⟨false, 223726620952714567⟩, ⟨false, 223726620952714567⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S13G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N8To9S13G0B0.c
      ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 223726620952714567⟩, ⟨false, 223726620952714567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S13G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨33, 100⟩, [(⟨false, 37598961087428870⟩, ⟨false, 172662303890407678⟩), (⟨false, 36836960347980349⟩, ⟨false, 164377558823155127⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S13G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N8To9S13G0B0.c
      ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S13G0B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨6439, 8192⟩, [⟨false, 11197935394794197⟩, ⟨false, 8080608065073372⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S13G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N8To9S13G0B0.c
      ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S13G0B0.highPanels =
      [some ⟨⟨6439, 8192⟩, ⟨1023, 1024⟩, [⟨false, 12026114817963054⟩, ⟨false, 11045279807688052⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S13G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ ⟨864221507, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨13793, 20000⟩ ⟨1, 1⟩ supCol3N8To9S13G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨33, 100⟩, [(⟨false, 37598961087428870⟩, ⟨false, 172662303890407678⟩), (⟨false, 36836960347980349⟩, ⟨false, 164377558823155127⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨6439, 8192⟩, [⟨false, 11197935394794197⟩, ⟨false, 8080608065073372⟩]⟩,
      some ⟨⟨6439, 8192⟩, ⟨1023, 1024⟩, [⟨false, 12026114817963054⟩, ⟨false, 11045279807688052⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S13G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ ⟨864221507, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2676095195799705905⟩ ⟨13793, 20000⟩ ⟨1, 1⟩ supCol3N8To9S13G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S13G0B0_bds supCol3N8To9Sl01_a0_eq supCol3N8To9Sl01_endN_eq supCol3N8To9Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N8To9S13G0B0.c ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 223726620952714567⟩, ⟨false, 223726620952714567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S13G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S13G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N8To9S13G0B0.c ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 223726620952714567⟩, ⟨false, 223726620952714567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N8To9S13G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N8To9S13G0B0.c ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S13G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S13G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N8To9S13G0B0.c ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S13G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S13G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N8To9S13G0B0.c ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S13G0B0.highPanels))) = []))))))
    supCol3N8To9S13G0B0_fin

private theorem supCol3N8To9S13G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ ⟨864221507, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2676095195799705905⟩ supCol3N8To9S13G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S13G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S13G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S13G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip13_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip13 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip13_head supCol3N8To9Strip13_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S13G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S13G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N8To9Strip14_dbase :
    computeStripDBaseHi supCol3N8To9Strip14.rhoLo supCol3N8To9Strip14.rhoHi supCol3N8To9Strip14.R
      supCol3N8To9Strip14.bRhoHiHi supCol3N8To9Strip14.bRhoLoHi supCol3N8To9Strip14.sRhoLo = some ⟨false, 2725803675064881383⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip14_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip14 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S14G0_head :
    checkSupportHGroupHeader ⟨3, 2⟩ supCol3N8To9S14G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S14G0B0_bds :
    computeSubcellBounds ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ ⟨850781059, 1000000000⟩ ⟨false, 2725803675064881383⟩
      ⟨33333, 50000⟩ ⟨1, 1⟩ supCol3N8To9S14G0B0 =
      some (⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩, ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩, ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩, ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S14G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N8To9S14G0B0.c
      ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S14G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 40032002131046428⟩, ⟨false, 174401159149819909⟩), (⟨false, 39010889527235104⟩, ⟨false, 165970284664127883⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S14G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N8To9S14G0B0.c
      ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S14G0B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨3051, 4096⟩, [⟨false, 8920831261432968⟩, ⟨false, 6277589344145455⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S14G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N8To9S14G0B0.c
      ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S14G0B0.highPanels =
      [some ⟨⟨3051, 4096⟩, ⟨1023, 1024⟩, [⟨false, 15090122276695844⟩, ⟨false, 13743079412789794⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S14G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ ⟨850781059, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨33333, 50000⟩ ⟨1, 1⟩ supCol3N8To9S14G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 40032002131046428⟩, ⟨false, 174401159149819909⟩), (⟨false, 39010889527235104⟩, ⟨false, 165970284664127883⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨3051, 4096⟩, [⟨false, 8920831261432968⟩, ⟨false, 6277589344145455⟩]⟩,
      some ⟨⟨3051, 4096⟩, ⟨1023, 1024⟩, [⟨false, 15090122276695844⟩, ⟨false, 13743079412789794⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S14G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ ⟨850781059, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2725803675064881383⟩ ⟨33333, 50000⟩ ⟨1, 1⟩ supCol3N8To9S14G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S14G0B0_bds supCol3N8To9Sl01_a0_eq supCol3N8To9Sl01_endN_eq supCol3N8To9Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N8To9S14G0B0.c ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S14G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S14G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N8To9S14G0B0.c ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N8To9S14G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N8To9S14G0B0.c ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S14G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S14G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N8To9S14G0B0.c ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S14G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S14G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N8To9S14G0B0.c ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S14G0B0.highPanels))) = []))))))
    supCol3N8To9S14G0B0_fin

private theorem supCol3N8To9S14G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ ⟨850781059, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2725803675064881383⟩ supCol3N8To9S14G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S14G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S14G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S14G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip14_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip14 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip14_head supCol3N8To9Strip14_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S14G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S14G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
