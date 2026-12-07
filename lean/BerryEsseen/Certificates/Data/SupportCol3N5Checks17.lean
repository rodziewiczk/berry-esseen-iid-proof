module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 17)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl17_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl17_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl17_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip17_dbase :
    computeStripDBaseHi supCol3N5Strip17.rhoLo supCol3N5Strip17.rhoHi supCol3N5Strip17.R
      supCol3N5Strip17.bRhoHiHi supCol3N5Strip17.bRhoLoHi supCol3N5Strip17.sRhoLo = some ⟨false, 2480477618242326412⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip17_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip17 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S17G0_head :
    checkSupportHGroupHeader ⟨391, 320⟩ supCol3N5S17G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S17G0B0_bds :
    computeSubcellBounds ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ ⟨929596377, 1000000000⟩ ⟨false, 2480477618242326412⟩
      ⟨81841, 100000⟩ ⟨1, 1⟩ supCol3N5S17G0B0 =
      some (⟨⟨false, 2480477618242326412⟩, ⟨false, 2480477618242326412⟩⟩, ⟨⟨false, 2222349177670391650⟩, ⟨false, 2222349177670391650⟩⟩, ⟨⟨false, 20138627286255904⟩, ⟨false, 20138627286255904⟩⟩, ⟨⟨false, 152375380135987390⟩, ⟨false, 152375380135987390⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S17G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ supCol3N5S17G0B0.c
      ⟨⟨false, 2480477618242326412⟩, ⟨false, 2480477618242326412⟩⟩ ⟨⟨false, 2222349177670391650⟩, ⟨false, 2222349177670391650⟩⟩ ⟨⟨false, 20138627286255904⟩, ⟨false, 20138627286255904⟩⟩ ⟨⟨false, 152375380135987390⟩, ⟨false, 152375380135987390⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S17G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4784071834312587⟩, ⟨false, 135468563796698126⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S17G0B0_low1 :
    evalSupportLowChunk16 [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ supCol3N5S17G0B0.c
      ⟨⟨false, 2480477618242326412⟩, ⟨false, 2480477618242326412⟩⟩ ⟨⟨false, 2222349177670391650⟩, ⟨false, 2222349177670391650⟩⟩ ⟨⟨false, 20138627286255904⟩, ⟨false, 20138627286255904⟩⟩ ⟨⟨false, 152375380135987390⟩, ⟨false, 152375380135987390⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S17G0B0.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨1733, 5120⟩, [(⟨false, 22770263683816297⟩, ⟨false, 59559890813629109⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S17G0B0_low2 :
    evalSupportLowChunk16 [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ supCol3N5S17G0B0.c
      ⟨⟨false, 2480477618242326412⟩, ⟨false, 2480477618242326412⟩⟩ ⟨⟨false, 2222349177670391650⟩, ⟨false, 2222349177670391650⟩⟩ ⟨⟨false, 20138627286255904⟩, ⟨false, 20138627286255904⟩⟩ ⟨⟨false, 152375380135987390⟩, ⟨false, 152375380135987390⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S17G0B0.lowPanels =
      [some ⟨⟨1733, 5120⟩, ⟨9, 25⟩, [(⟨false, 1915037369985563⟩, ⟨false, 1466379583939236⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S17G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ supCol3N5S17G0B0.c
      ⟨⟨false, 2480477618242326412⟩, ⟨false, 2480477618242326412⟩⟩ ⟨⟨false, 2222349177670391650⟩, ⟨false, 2222349177670391650⟩⟩ ⟨⟨false, 20138627286255904⟩, ⟨false, 20138627286255904⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S17G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4933984699496034⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S17G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ supCol3N5S17G0B0.c
      ⟨⟨false, 2480477618242326412⟩, ⟨false, 2480477618242326412⟩⟩ ⟨⟨false, 2222349177670391650⟩, ⟨false, 2222349177670391650⟩⟩ ⟨⟨false, 20138627286255904⟩, ⟨false, 20138627286255904⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S17G0B0.highPanels =
      [some ⟨⟨31, 50⟩, ⟨1781, 2048⟩, [⟨false, 13828059988877954⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S17G0B0_high2 :
    evalSupportHighChunk16 [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ supCol3N5S17G0B0.c
      ⟨⟨false, 2480477618242326412⟩, ⟨false, 2480477618242326412⟩⟩ ⟨⟨false, 2222349177670391650⟩, ⟨false, 2222349177670391650⟩⟩ ⟨⟨false, 20138627286255904⟩, ⟨false, 20138627286255904⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S17G0B0.highPanels =
      [some ⟨⟨1781, 2048⟩, ⟨1023, 1024⟩, [⟨false, 7566193815556144⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S17G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ ⟨929596377, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨81841, 100000⟩ ⟨1, 1⟩ supCol3N5S17G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4784071834312587⟩, ⟨false, 135468563796698126⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨1733, 5120⟩, [(⟨false, 22770263683816297⟩, ⟨false, 59559890813629109⟩)]⟩,
      some ⟨⟨1733, 5120⟩, ⟨9, 25⟩, [(⟨false, 1915037369985563⟩, ⟨false, 1466379583939236⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4933984699496034⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1781, 2048⟩, [⟨false, 13828059988877954⟩]⟩,
      some ⟨⟨1781, 2048⟩, ⟨1023, 1024⟩, [⟨false, 7566193815556144⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S17G0B0_ok :
    checkSupportSubcellSpec [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ ⟨929596377, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2480477618242326412⟩ ⟨81841, 100000⟩ ⟨1, 1⟩ supCol3N5S17G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S17G0B0_bds supCol3N5Sl17_a0_eq supCol3N5Sl17_endN_eq supCol3N5Sl17_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ supCol3N5S17G0B0.c ⟨⟨false, 2480477618242326412⟩, ⟨false, 2480477618242326412⟩⟩ ⟨⟨false, 2222349177670391650⟩, ⟨false, 2222349177670391650⟩⟩ ⟨⟨false, 20138627286255904⟩, ⟨false, 20138627286255904⟩⟩ ⟨⟨false, 152375380135987390⟩, ⟨false, 152375380135987390⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S17G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S17G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ supCol3N5S17G0B0.c ⟨⟨false, 2480477618242326412⟩, ⟨false, 2480477618242326412⟩⟩ ⟨⟨false, 2222349177670391650⟩, ⟨false, 2222349177670391650⟩⟩ ⟨⟨false, 20138627286255904⟩, ⟨false, 20138627286255904⟩⟩ ⟨⟨false, 152375380135987390⟩, ⟨false, 152375380135987390⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S17G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S17G0B0_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ supCol3N5S17G0B0.c ⟨⟨false, 2480477618242326412⟩, ⟨false, 2480477618242326412⟩⟩ ⟨⟨false, 2222349177670391650⟩, ⟨false, 2222349177670391650⟩⟩ ⟨⟨false, 20138627286255904⟩, ⟨false, 20138627286255904⟩⟩ ⟨⟨false, 152375380135987390⟩, ⟨false, 152375380135987390⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S17G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S17G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ supCol3N5S17G0B0.c ⟨⟨false, 2480477618242326412⟩, ⟨false, 2480477618242326412⟩⟩ ⟨⟨false, 2222349177670391650⟩, ⟨false, 2222349177670391650⟩⟩ ⟨⟨false, 20138627286255904⟩, ⟨false, 20138627286255904⟩⟩ ⟨⟨false, 152375380135987390⟩, ⟨false, 152375380135987390⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S17G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ supCol3N5S17G0B0.c ⟨⟨false, 2480477618242326412⟩, ⟨false, 2480477618242326412⟩⟩ ⟨⟨false, 2222349177670391650⟩, ⟨false, 2222349177670391650⟩⟩ ⟨⟨false, 20138627286255904⟩, ⟨false, 20138627286255904⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S17G0B0.highPanels)) (congrArg₂ List.append supCol3N5S17G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ supCol3N5S17G0B0.c ⟨⟨false, 2480477618242326412⟩, ⟨false, 2480477618242326412⟩⟩ ⟨⟨false, 2222349177670391650⟩, ⟨false, 2222349177670391650⟩⟩ ⟨⟨false, 20138627286255904⟩, ⟨false, 20138627286255904⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S17G0B0.highPanels)) (congrArg₂ List.append supCol3N5S17G0B0_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ supCol3N5S17G0B0.c ⟨⟨false, 2480477618242326412⟩, ⟨false, 2480477618242326412⟩⟩ ⟨⟨false, 2222349177670391650⟩, ⟨false, 2222349177670391650⟩⟩ ⟨⟨false, 20138627286255904⟩, ⟨false, 20138627286255904⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S17G0B0.highPanels)) (congrArg₂ List.append supCol3N5S17G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ supCol3N5S17G0B0.c ⟨⟨false, 2480477618242326412⟩, ⟨false, 2480477618242326412⟩⟩ ⟨⟨false, 2222349177670391650⟩, ⟨false, 2222349177670391650⟩⟩ ⟨⟨false, 20138627286255904⟩, ⟨false, 20138627286255904⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S17G0B0.highPanels))) = []))))))))
    supCol3N5S17G0B0_fin

private theorem supCol3N5S17G0_ok :
    checkSupportHGroupSpec [5] ⟨39, 32⟩ ⟨391, 320⟩ ⟨13, 5⟩ ⟨929596377, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2480477618242326412⟩ supCol3N5S17G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S17G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S17G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S17G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip17_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip17 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip17_head supCol3N5Strip17_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S17G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S17G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip18_dbase :
    computeStripDBaseHi supCol3N5Strip18.rhoLo supCol3N5Strip18.rhoHi supCol3N5Strip18.R
      supCol3N5Strip18.bRhoHiHi supCol3N5Strip18.bRhoLoHi supCol3N5Strip18.sRhoLo = some ⟨false, 2482994234902247816⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip18_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip18 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S18G0_head :
    checkSupportHGroupHeader ⟨49, 40⟩ supCol3N5S18G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S18G0B0_bds :
    computeSubcellBounds ⟨391, 320⟩ ⟨49, 40⟩ ⟨13, 5⟩ ⟨464327097, 500000000⟩ ⟨false, 2482994234902247816⟩
      ⟨2551, 3125⟩ ⟨1, 1⟩ supCol3N5S18G0B0 =
      some (⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩, ⟨⟨false, 2237411539262835942⟩, ⟨false, 2237411539262835942⟩⟩, ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩, ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S18G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨391, 320⟩ ⟨49, 40⟩ ⟨13, 5⟩ supCol3N5S18G0B0.c
      ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2237411539262835942⟩, ⟨false, 2237411539262835942⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S18G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨601, 3200⟩, [(⟨false, 9324417887725373⟩, ⟨false, 159482830000488883⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S18G0B0_low1 :
    evalSupportLowChunk16 [5] ⟨391, 320⟩ ⟨49, 40⟩ ⟨13, 5⟩ supCol3N5S18G0B0.c
      ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2237411539262835942⟩, ⟨false, 2237411539262835942⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S18G0B0.lowPanels =
      [some ⟨⟨601, 3200⟩, ⟨9, 25⟩, [(⟨false, 20417158837357367⟩, ⟨false, 37022212841025210⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S18G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨391, 320⟩ ⟨49, 40⟩ ⟨13, 5⟩ supCol3N5S18G0B0.c
      ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2237411539262835942⟩, ⟨false, 2237411539262835942⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S18G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨16261, 25600⟩, [⟨false, 5252744333783745⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S18G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨391, 320⟩ ⟨49, 40⟩ ⟨13, 5⟩ supCol3N5S18G0B0.c
      ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2237411539262835942⟩, ⟨false, 2237411539262835942⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S18G0B0.highPanels =
      [some ⟨⟨16261, 25600⟩, ⟨1023, 1024⟩, [⟨false, 21466442367646179⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S18G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨391, 320⟩ ⟨49, 40⟩ ⟨13, 5⟩ ⟨464327097, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2551, 3125⟩ ⟨1, 1⟩ supCol3N5S18G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨601, 3200⟩, [(⟨false, 9324417887725373⟩, ⟨false, 159482830000488883⟩)]⟩,
      some ⟨⟨601, 3200⟩, ⟨9, 25⟩, [(⟨false, 20417158837357367⟩, ⟨false, 37022212841025210⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨16261, 25600⟩, [⟨false, 5252744333783745⟩]⟩,
      some ⟨⟨16261, 25600⟩, ⟨1023, 1024⟩, [⟨false, 21466442367646179⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S18G0B0_ok :
    checkSupportSubcellSpec [5] ⟨391, 320⟩ ⟨49, 40⟩ ⟨13, 5⟩ ⟨464327097, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2482994234902247816⟩ ⟨2551, 3125⟩ ⟨1, 1⟩ supCol3N5S18G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S18G0B0_bds supCol3N5Sl17_a0_eq supCol3N5Sl17_endN_eq supCol3N5Sl17_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨391, 320⟩ ⟨49, 40⟩ ⟨13, 5⟩ supCol3N5S18G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2237411539262835942⟩, ⟨false, 2237411539262835942⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S18G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S18G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨391, 320⟩ ⟨49, 40⟩ ⟨13, 5⟩ supCol3N5S18G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2237411539262835942⟩, ⟨false, 2237411539262835942⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S18G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S18G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨391, 320⟩ ⟨49, 40⟩ ⟨13, 5⟩ supCol3N5S18G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2237411539262835942⟩, ⟨false, 2237411539262835942⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S18G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨391, 320⟩ ⟨49, 40⟩ ⟨13, 5⟩ supCol3N5S18G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2237411539262835942⟩, ⟨false, 2237411539262835942⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S18G0B0.highPanels)) (congrArg₂ List.append supCol3N5S18G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨391, 320⟩ ⟨49, 40⟩ ⟨13, 5⟩ supCol3N5S18G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2237411539262835942⟩, ⟨false, 2237411539262835942⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S18G0B0.highPanels)) (congrArg₂ List.append supCol3N5S18G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨391, 320⟩ ⟨49, 40⟩ ⟨13, 5⟩ supCol3N5S18G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2237411539262835942⟩, ⟨false, 2237411539262835942⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S18G0B0.highPanels))) = []))))))
    supCol3N5S18G0B0_fin

private theorem supCol3N5S18G0_ok :
    checkSupportHGroupSpec [5] ⟨391, 320⟩ ⟨49, 40⟩ ⟨13, 5⟩ ⟨464327097, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2482994234902247816⟩ supCol3N5S18G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S18G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S18G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S18G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip18_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip18 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip18_head supCol3N5Strip18_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S18G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S18G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
