module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN4Data

/-!
# Bounded-Support Prawitz Upper-Tail Cover `n = 4` on `[979013/533000, 27/10]` (`target = 256/625`) — Kernel Verification

Verifies all subcells, `h`-groups, `ρ`-strips, and full cover via modular 16-panel
C++ kernel definitional reduction (`prawitz_kernel_eq_rfl` / `prawitz_kernel_rfl`).
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN4_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN4_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN4_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN4Strip00_dbase :
    computeStripDBaseHi supTailN4Strip00.rhoLo supTailN4Strip00.rhoHi supTailN4Strip00.R
      supTailN4Strip00.bRhoHiHi supTailN4Strip00.bRhoLoHi supTailN4Strip00.sRhoLo = some ⟨false, 3272545179400050867⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN4Strip00_head :
    checkSupportStripHeader [4] ⟨1, 1024⟩ ⟨256, 625⟩ supTailN4Strip00 = true := by
  prawitz_kernel_rfl

private theorem supTailN4S00G0_head :
    checkSupportHGroupHeader ⟨2, 1⟩ supTailN4S00G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN4S00G0B0_bds :
    computeSubcellBounds ⟨979013, 533000⟩ ⟨2, 1⟩ ⟨9, 2⟩ ⟨732050807, 1000000000⟩ ⟨false, 3272545179400050867⟩
      ⟨1, 2⟩ ⟨1, 1⟩ supTailN4S00G0B0 =
      some (⟨⟨false, 3272545179400050867⟩, ⟨false, 3272545179400050867⟩⟩, ⟨⟨false, 8128096607478271205⟩, ⟨false, 8128096607478271205⟩⟩, ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩, ⟨⟨false, 357638118159806345⟩, ⟨false, 357638118159806345⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN4S00G0B0_low0 :
    evalSupportLowChunk16 [4] ⟨979013, 533000⟩ ⟨2, 1⟩ ⟨9, 2⟩ supTailN4S00G0B0.c
      ⟨⟨false, 3272545179400050867⟩, ⟨false, 3272545179400050867⟩⟩ ⟨⟨false, 8128096607478271205⟩, ⟨false, 8128096607478271205⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 357638118159806345⟩, ⟨false, 357638118159806345⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN4S00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨147, 512⟩, [(⟨false, 27060581235792876⟩, ⟨false, 232502417814506291⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN4S00G0B0_low1 :
    evalSupportLowChunk16 [4] ⟨979013, 533000⟩ ⟨2, 1⟩ ⟨9, 2⟩ supTailN4S00G0B0.c
      ⟨⟨false, 3272545179400050867⟩, ⟨false, 3272545179400050867⟩⟩ ⟨⟨false, 8128096607478271205⟩, ⟨false, 8128096607478271205⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 357638118159806345⟩, ⟨false, 357638118159806345⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN4S00G0B0.lowPanels =
      [some ⟨⟨147, 512⟩, ⟨9, 20⟩, [(⟨false, 45151100104970453⟩, ⟨false, 39506988599441858⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN4S00G0B0_high0 :
    evalSupportHighChunk16 [4] ⟨979013, 533000⟩ ⟨2, 1⟩ ⟨9, 2⟩ supTailN4S00G0B0.c
      ⟨⟨false, 3272545179400050867⟩, ⟨false, 3272545179400050867⟩⟩ ⟨⟨false, 8128096607478271205⟩, ⟨false, 8128096607478271205⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN4S00G0B0.highPanels =
      [some ⟨⟨9, 20⟩, ⟨1705, 2048⟩, [⟨false, 62721286979930687⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN4S00G0B0_high1 :
    evalSupportHighChunk16 [4] ⟨979013, 533000⟩ ⟨2, 1⟩ ⟨9, 2⟩ supTailN4S00G0B0.c
      ⟨⟨false, 3272545179400050867⟩, ⟨false, 3272545179400050867⟩⟩ ⟨⟨false, 8128096607478271205⟩, ⟨false, 8128096607478271205⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN4S00G0B0.highPanels =
      [some ⟨⟨1705, 2048⟩, ⟨1023, 1024⟩, [⟨false, 13170132666362180⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN4S00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [4] ⟨979013, 533000⟩ ⟨2, 1⟩ ⟨9, 2⟩ ⟨732050807, 1000000000⟩
      ⟨1, 1024⟩ ⟨256, 625⟩ ⟨1, 2⟩ ⟨1, 1⟩ supTailN4S00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨147, 512⟩, [(⟨false, 27060581235792876⟩, ⟨false, 232502417814506291⟩)]⟩,
      some ⟨⟨147, 512⟩, ⟨9, 20⟩, [(⟨false, 45151100104970453⟩, ⟨false, 39506988599441858⟩)]⟩]
      [some ⟨⟨9, 20⟩, ⟨1705, 2048⟩, [⟨false, 62721286979930687⟩]⟩,
      some ⟨⟨1705, 2048⟩, ⟨1023, 1024⟩, [⟨false, 13170132666362180⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN4S00G0B0_ok :
    checkSupportSubcellSpec [4] ⟨979013, 533000⟩ ⟨2, 1⟩ ⟨9, 2⟩ ⟨732050807, 1000000000⟩
      ⟨1, 1024⟩ ⟨256, 625⟩ ⟨false, 3272545179400050867⟩ ⟨1, 2⟩ ⟨1, 1⟩ supTailN4S00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN4S00G0B0_bds supTailN4_a0_eq supTailN4_endN_eq supTailN4_endH_eq
    (Eq.trans (evalSupportLowChunks_step [4] ⟨979013, 533000⟩ ⟨2, 1⟩ ⟨9, 2⟩ supTailN4S00G0B0.c ⟨⟨false, 3272545179400050867⟩, ⟨false, 3272545179400050867⟩⟩ ⟨⟨false, 8128096607478271205⟩, ⟨false, 8128096607478271205⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 357638118159806345⟩, ⟨false, 357638118159806345⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN4S00G0B0.lowPanels)) (congrArg₂ List.append supTailN4S00G0B0_low0 (Eq.trans (evalSupportLowChunks_step [4] ⟨979013, 533000⟩ ⟨2, 1⟩ ⟨9, 2⟩ supTailN4S00G0B0.c ⟨⟨false, 3272545179400050867⟩, ⟨false, 3272545179400050867⟩⟩ ⟨⟨false, 8128096607478271205⟩, ⟨false, 8128096607478271205⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 357638118159806345⟩, ⟨false, 357638118159806345⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN4S00G0B0.lowPanels)) (congrArg₂ List.append supTailN4S00G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [4] ⟨979013, 533000⟩ ⟨2, 1⟩ ⟨9, 2⟩ supTailN4S00G0B0.c ⟨⟨false, 3272545179400050867⟩, ⟨false, 3272545179400050867⟩⟩ ⟨⟨false, 8128096607478271205⟩, ⟨false, 8128096607478271205⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 357638118159806345⟩, ⟨false, 357638118159806345⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN4S00G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [4] ⟨979013, 533000⟩ ⟨2, 1⟩ ⟨9, 2⟩ supTailN4S00G0B0.c ⟨⟨false, 3272545179400050867⟩, ⟨false, 3272545179400050867⟩⟩ ⟨⟨false, 8128096607478271205⟩, ⟨false, 8128096607478271205⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN4S00G0B0.highPanels)) (congrArg₂ List.append supTailN4S00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [4] ⟨979013, 533000⟩ ⟨2, 1⟩ ⟨9, 2⟩ supTailN4S00G0B0.c ⟨⟨false, 3272545179400050867⟩, ⟨false, 3272545179400050867⟩⟩ ⟨⟨false, 8128096607478271205⟩, ⟨false, 8128096607478271205⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN4S00G0B0.highPanels)) (congrArg₂ List.append supTailN4S00G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [4] ⟨979013, 533000⟩ ⟨2, 1⟩ ⟨9, 2⟩ supTailN4S00G0B0.c ⟨⟨false, 3272545179400050867⟩, ⟨false, 3272545179400050867⟩⟩ ⟨⟨false, 8128096607478271205⟩, ⟨false, 8128096607478271205⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN4S00G0B0.highPanels))) = []))))))
    supTailN4S00G0B0_fin

private theorem supTailN4S00G0_ok :
    checkSupportHGroupSpec [4] ⟨979013, 533000⟩ ⟨2, 1⟩ ⟨9, 2⟩ ⟨732050807, 1000000000⟩
      ⟨1, 1024⟩ ⟨256, 625⟩ ⟨false, 3272545179400050867⟩ supTailN4S00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN4S00G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN4S00G0B0] at hsc
  cases hsc with
  | head => exact supTailN4S00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN4Strip00_ok :
    checkSupportStripSpec [4] ⟨1, 1024⟩ ⟨256, 625⟩ supTailN4Strip00 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN4Strip00_head supTailN4Strip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN4S00G0] at hgrp
  cases hgrp with
  | head => exact supTailN4S00G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN4Strip01_dbase :
    computeStripDBaseHi supTailN4Strip01.rhoLo supTailN4Strip01.rhoHi supTailN4Strip01.R
      supTailN4Strip01.bRhoHiHi supTailN4Strip01.bRhoLoHi supTailN4Strip01.sRhoLo = some ⟨false, 3574056773705063276⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN4Strip01_head :
    checkSupportStripHeader [4] ⟨1, 1024⟩ ⟨256, 625⟩ supTailN4Strip01 = true := by
  prawitz_kernel_rfl

private theorem supTailN4S01G0_head :
    checkSupportHGroupHeader ⟨9, 4⟩ supTailN4S01G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN4S01G0B0_bds :
    computeSubcellBounds ⟨2, 1⟩ ⟨9, 4⟩ ⟨5, 1⟩ ⟨170526009, 250000000⟩ ⟨false, 3574056773705063276⟩
      ⟨11111, 25000⟩ ⟨1, 1⟩ supTailN4S01G0B0 =
      some (⟨⟨false, 3574056773705063276⟩, ⟨false, 3574056773705063276⟩⟩, ⟨⟨false, 10585915633208322271⟩, ⟨false, 10585915633208322271⟩⟩, ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩, ⟨⟨false, 411999603820123934⟩, ⟨false, 411999603820123934⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN4S01G0B0_low0 :
    evalSupportLowChunk16 [4] ⟨2, 1⟩ ⟨9, 4⟩ ⟨5, 1⟩ supTailN4S01G0B0.c
      ⟨⟨false, 3574056773705063276⟩, ⟨false, 3574056773705063276⟩⟩ ⟨⟨false, 10585915633208322271⟩, ⟨false, 10585915633208322271⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 411999603820123934⟩, ⟨false, 411999603820123934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN4S01G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2329, 6400⟩, [(⟨false, 45645006700466639⟩, ⟨false, 269806011555239721⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN4S01G0B0_low1 :
    evalSupportLowChunk16 [4] ⟨2, 1⟩ ⟨9, 4⟩ ⟨5, 1⟩ supTailN4S01G0B0.c
      ⟨⟨false, 3574056773705063276⟩, ⟨false, 3574056773705063276⟩⟩ ⟨⟨false, 10585915633208322271⟩, ⟨false, 10585915633208322271⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 411999603820123934⟩, ⟨false, 411999603820123934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN4S01G0B0.lowPanels =
      [some ⟨⟨2329, 6400⟩, ⟨12, 25⟩, [(⟨false, 36528660190400851⟩, ⟨false, 23676569697322716⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN4S01G0B0_high0 :
    evalSupportHighChunk16 [4] ⟨2, 1⟩ ⟨9, 4⟩ ⟨5, 1⟩ supTailN4S01G0B0.c
      ⟨⟨false, 3574056773705063276⟩, ⟨false, 3574056773705063276⟩⟩ ⟨⟨false, 10585915633208322271⟩, ⟨false, 10585915633208322271⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN4S01G0B0.highPanels =
      [some ⟨⟨12, 25⟩, ⟨889, 1024⟩, [⟨false, 71664064786186202⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN4S01G0B0_high1 :
    evalSupportHighChunk16 [4] ⟨2, 1⟩ ⟨9, 4⟩ ⟨5, 1⟩ supTailN4S01G0B0.c
      ⟨⟨false, 3574056773705063276⟩, ⟨false, 3574056773705063276⟩⟩ ⟨⟨false, 10585915633208322271⟩, ⟨false, 10585915633208322271⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN4S01G0B0.highPanels =
      [some ⟨⟨889, 1024⟩, ⟨1023, 1024⟩, [⟨false, 8705394980453721⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN4S01G0B0_fin :
    checkSupportSubcellHeaderAndFinish [4] ⟨2, 1⟩ ⟨9, 4⟩ ⟨5, 1⟩ ⟨170526009, 250000000⟩
      ⟨1, 1024⟩ ⟨256, 625⟩ ⟨11111, 25000⟩ ⟨1, 1⟩ supTailN4S01G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨2329, 6400⟩, [(⟨false, 45645006700466639⟩, ⟨false, 269806011555239721⟩)]⟩,
      some ⟨⟨2329, 6400⟩, ⟨12, 25⟩, [(⟨false, 36528660190400851⟩, ⟨false, 23676569697322716⟩)]⟩]
      [some ⟨⟨12, 25⟩, ⟨889, 1024⟩, [⟨false, 71664064786186202⟩]⟩,
      some ⟨⟨889, 1024⟩, ⟨1023, 1024⟩, [⟨false, 8705394980453721⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN4S01G0B0_ok :
    checkSupportSubcellSpec [4] ⟨2, 1⟩ ⟨9, 4⟩ ⟨5, 1⟩ ⟨170526009, 250000000⟩
      ⟨1, 1024⟩ ⟨256, 625⟩ ⟨false, 3574056773705063276⟩ ⟨11111, 25000⟩ ⟨1, 1⟩ supTailN4S01G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN4S01G0B0_bds supTailN4_a0_eq supTailN4_endN_eq supTailN4_endH_eq
    (Eq.trans (evalSupportLowChunks_step [4] ⟨2, 1⟩ ⟨9, 4⟩ ⟨5, 1⟩ supTailN4S01G0B0.c ⟨⟨false, 3574056773705063276⟩, ⟨false, 3574056773705063276⟩⟩ ⟨⟨false, 10585915633208322271⟩, ⟨false, 10585915633208322271⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 411999603820123934⟩, ⟨false, 411999603820123934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN4S01G0B0.lowPanels)) (congrArg₂ List.append supTailN4S01G0B0_low0 (Eq.trans (evalSupportLowChunks_step [4] ⟨2, 1⟩ ⟨9, 4⟩ ⟨5, 1⟩ supTailN4S01G0B0.c ⟨⟨false, 3574056773705063276⟩, ⟨false, 3574056773705063276⟩⟩ ⟨⟨false, 10585915633208322271⟩, ⟨false, 10585915633208322271⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 411999603820123934⟩, ⟨false, 411999603820123934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN4S01G0B0.lowPanels)) (congrArg₂ List.append supTailN4S01G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [4] ⟨2, 1⟩ ⟨9, 4⟩ ⟨5, 1⟩ supTailN4S01G0B0.c ⟨⟨false, 3574056773705063276⟩, ⟨false, 3574056773705063276⟩⟩ ⟨⟨false, 10585915633208322271⟩, ⟨false, 10585915633208322271⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 411999603820123934⟩, ⟨false, 411999603820123934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN4S01G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [4] ⟨2, 1⟩ ⟨9, 4⟩ ⟨5, 1⟩ supTailN4S01G0B0.c ⟨⟨false, 3574056773705063276⟩, ⟨false, 3574056773705063276⟩⟩ ⟨⟨false, 10585915633208322271⟩, ⟨false, 10585915633208322271⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN4S01G0B0.highPanels)) (congrArg₂ List.append supTailN4S01G0B0_high0 (Eq.trans (evalSupportHighChunks_step [4] ⟨2, 1⟩ ⟨9, 4⟩ ⟨5, 1⟩ supTailN4S01G0B0.c ⟨⟨false, 3574056773705063276⟩, ⟨false, 3574056773705063276⟩⟩ ⟨⟨false, 10585915633208322271⟩, ⟨false, 10585915633208322271⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN4S01G0B0.highPanels)) (congrArg₂ List.append supTailN4S01G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [4] ⟨2, 1⟩ ⟨9, 4⟩ ⟨5, 1⟩ supTailN4S01G0B0.c ⟨⟨false, 3574056773705063276⟩, ⟨false, 3574056773705063276⟩⟩ ⟨⟨false, 10585915633208322271⟩, ⟨false, 10585915633208322271⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN4S01G0B0.highPanels))) = []))))))
    supTailN4S01G0B0_fin

private theorem supTailN4S01G0_ok :
    checkSupportHGroupSpec [4] ⟨2, 1⟩ ⟨9, 4⟩ ⟨5, 1⟩ ⟨170526009, 250000000⟩
      ⟨1, 1024⟩ ⟨256, 625⟩ ⟨false, 3574056773705063276⟩ supTailN4S01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN4S01G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN4S01G0B0] at hsc
  cases hsc with
  | head => exact supTailN4S01G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN4Strip01_ok :
    checkSupportStripSpec [4] ⟨1, 1024⟩ ⟨256, 625⟩ supTailN4Strip01 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN4Strip01_head supTailN4Strip01_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN4S01G0] at hgrp
  cases hgrp with
  | head => exact supTailN4S01G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN4Strip02_dbase :
    computeStripDBaseHi supTailN4Strip02.rhoLo supTailN4Strip02.rhoHi supTailN4Strip02.R
      supTailN4Strip02.bRhoHiHi supTailN4Strip02.bRhoLoHi supTailN4Strip02.sRhoLo = some ⟨false, 4172735191812656290⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN4Strip02_head :
    checkSupportStripHeader [4] ⟨1, 1024⟩ ⟨256, 625⟩ supTailN4Strip02 = true := by
  prawitz_kernel_rfl

private theorem supTailN4S02G0_head :
    checkSupportHGroupHeader ⟨27, 10⟩ supTailN4S02G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN4S02G0B0_bds :
    computeSubcellBounds ⟨9, 4⟩ ⟨27, 10⟩ ⟨6, 1⟩ ⟨605121479, 1000000000⟩ ⟨false, 4172735191812656290⟩
      ⟨37037, 100000⟩ ⟨1, 1⟩ supTailN4S02G0B0 =
      some (⟨⟨false, 4172735191812656290⟩, ⟨false, 4172735191812656290⟩⟩, ⟨⟨false, 15928054017491516761⟩, ⟨false, 15928054017491516761⟩⟩, ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩, ⟨⟨false, 505616950143890286⟩, ⟨false, 505616950143890286⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN4S02G0B0_low0 :
    evalSupportLowChunk16 [4] ⟨9, 4⟩ ⟨27, 10⟩ ⟨6, 1⟩ supTailN4S02G0B0.c
      ⟨⟨false, 4172735191812656290⟩, ⟨false, 4172735191812656290⟩⟩ ⟨⟨false, 15928054017491516761⟩, ⟨false, 15928054017491516761⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 505616950143890286⟩, ⟨false, 505616950143890286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN4S02G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨53, 100⟩, [(⟨false, 94567959549698064⟩, ⟨false, 332209219514337597⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN4S02G0B0_high0 :
    evalSupportHighChunk16 [4] ⟨9, 4⟩ ⟨27, 10⟩ ⟨6, 1⟩ supTailN4S02G0B0.c
      ⟨⟨false, 4172735191812656290⟩, ⟨false, 4172735191812656290⟩⟩ ⟨⟨false, 15928054017491516761⟩, ⟨false, 15928054017491516761⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN4S02G0B0.highPanels =
      [some ⟨⟨53, 100⟩, ⟨9953, 11264⟩, [⟨false, 74775041831547710⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN4S02G0B0_high1 :
    evalSupportHighChunk16 [4] ⟨9, 4⟩ ⟨27, 10⟩ ⟨6, 1⟩ supTailN4S02G0B0.c
      ⟨⟨false, 4172735191812656290⟩, ⟨false, 4172735191812656290⟩⟩ ⟨⟨false, 15928054017491516761⟩, ⟨false, 15928054017491516761⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN4S02G0B0.highPanels =
      [some ⟨⟨9953, 11264⟩, ⟨1023, 1024⟩, [⟨false, 7025445371229818⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN4S02G0B0_fin :
    checkSupportSubcellHeaderAndFinish [4] ⟨9, 4⟩ ⟨27, 10⟩ ⟨6, 1⟩ ⟨605121479, 1000000000⟩
      ⟨1, 1024⟩ ⟨256, 625⟩ ⟨37037, 100000⟩ ⟨1, 1⟩ supTailN4S02G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨53, 100⟩, [(⟨false, 94567959549698064⟩, ⟨false, 332209219514337597⟩)]⟩]
      [some ⟨⟨53, 100⟩, ⟨9953, 11264⟩, [⟨false, 74775041831547710⟩]⟩,
      some ⟨⟨9953, 11264⟩, ⟨1023, 1024⟩, [⟨false, 7025445371229818⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN4S02G0B0_ok :
    checkSupportSubcellSpec [4] ⟨9, 4⟩ ⟨27, 10⟩ ⟨6, 1⟩ ⟨605121479, 1000000000⟩
      ⟨1, 1024⟩ ⟨256, 625⟩ ⟨false, 4172735191812656290⟩ ⟨37037, 100000⟩ ⟨1, 1⟩ supTailN4S02G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN4S02G0B0_bds supTailN4_a0_eq supTailN4_endN_eq supTailN4_endH_eq
    (Eq.trans (evalSupportLowChunks_step [4] ⟨9, 4⟩ ⟨27, 10⟩ ⟨6, 1⟩ supTailN4S02G0B0.c ⟨⟨false, 4172735191812656290⟩, ⟨false, 4172735191812656290⟩⟩ ⟨⟨false, 15928054017491516761⟩, ⟨false, 15928054017491516761⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 505616950143890286⟩, ⟨false, 505616950143890286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN4S02G0B0.lowPanels)) (congrArg₂ List.append supTailN4S02G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [4] ⟨9, 4⟩ ⟨27, 10⟩ ⟨6, 1⟩ supTailN4S02G0B0.c ⟨⟨false, 4172735191812656290⟩, ⟨false, 4172735191812656290⟩⟩ ⟨⟨false, 15928054017491516761⟩, ⟨false, 15928054017491516761⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 505616950143890286⟩, ⟨false, 505616950143890286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN4S02G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [4] ⟨9, 4⟩ ⟨27, 10⟩ ⟨6, 1⟩ supTailN4S02G0B0.c ⟨⟨false, 4172735191812656290⟩, ⟨false, 4172735191812656290⟩⟩ ⟨⟨false, 15928054017491516761⟩, ⟨false, 15928054017491516761⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN4S02G0B0.highPanels)) (congrArg₂ List.append supTailN4S02G0B0_high0 (Eq.trans (evalSupportHighChunks_step [4] ⟨9, 4⟩ ⟨27, 10⟩ ⟨6, 1⟩ supTailN4S02G0B0.c ⟨⟨false, 4172735191812656290⟩, ⟨false, 4172735191812656290⟩⟩ ⟨⟨false, 15928054017491516761⟩, ⟨false, 15928054017491516761⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN4S02G0B0.highPanels)) (congrArg₂ List.append supTailN4S02G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [4] ⟨9, 4⟩ ⟨27, 10⟩ ⟨6, 1⟩ supTailN4S02G0B0.c ⟨⟨false, 4172735191812656290⟩, ⟨false, 4172735191812656290⟩⟩ ⟨⟨false, 15928054017491516761⟩, ⟨false, 15928054017491516761⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN4S02G0B0.highPanels))) = []))))))
    supTailN4S02G0B0_fin

private theorem supTailN4S02G0_ok :
    checkSupportHGroupSpec [4] ⟨9, 4⟩ ⟨27, 10⟩ ⟨6, 1⟩ ⟨605121479, 1000000000⟩
      ⟨1, 1024⟩ ⟨256, 625⟩ ⟨false, 4172735191812656290⟩ supTailN4S02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN4S02G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN4S02G0B0] at hsc
  cases hsc with
  | head => exact supTailN4S02G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN4Strip02_ok :
    checkSupportStripSpec [4] ⟨1, 1024⟩ ⟨256, 625⟩ supTailN4Strip02 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN4Strip02_head supTailN4Strip02_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN4S02G0] at hgrp
  cases hgrp with
  | head => exact supTailN4S02G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN4Cover_head :
    checkSupportCoverHeader supTailN4Cover = true := by
  prawitz_kernel_rfl

theorem supTailN4Cover_ok :
    checkSupportCoverSpec supTailN4Cover = true := by
  refine checkSupportCoverSpec_of_strips supTailN4Cover_head ?_
  intro strip hstrip
  change strip ∈ [supTailN4Strip00, supTailN4Strip01, supTailN4Strip02] at hstrip
  cases hstrip with
  | head => exact supTailN4Strip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact supTailN4Strip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact supTailN4Strip02_ok
      | tail _ hstrip =>
        nomatch hstrip

end BerryEsseen
