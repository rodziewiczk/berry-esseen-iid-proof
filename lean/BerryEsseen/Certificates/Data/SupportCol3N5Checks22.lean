module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 22)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl22_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl22_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl22_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip35_dbase :
    computeStripDBaseHi supCol3N5Strip35.rhoLo supCol3N5Strip35.rhoHi supCol3N5Strip35.R
      supCol3N5Strip35.bRhoHiHi supCol3N5Strip35.bRhoLoHi supCol3N5Strip35.sRhoLo = some ⟨false, 2811275574335862136⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip35_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip35 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S35G0_head :
    checkSupportHGroupHeader ⟨8, 5⟩ supCol3N5S35G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S35G0B0_bds :
    computeSubcellBounds ⟨31, 20⟩ ⟨8, 5⟩ ⟨133, 40⟩ ⟨644381, 781250⟩ ⟨false, 2811275574335862136⟩
      ⟨5, 8⟩ ⟨1, 1⟩ supCol3N5S35G0B0 =
      some (⟨⟨false, 2811275574335862136⟩, ⟨false, 2811275574335862136⟩⟩, ⟨⟨false, 4535841868467466898⟩, ⟨false, 4535841868467466898⟩⟩, ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩, ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S35G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨31, 20⟩ ⟨8, 5⟩ ⟨133, 40⟩ supCol3N5S35G0B0.c
      ⟨⟨false, 2811275574335862136⟩, ⟨false, 2811275574335862136⟩⟩ ⟨⟨false, 4535841868467466898⟩, ⟨false, 4535841868467466898⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S35G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 53685956043262199⟩, ⟨false, 215652620195739619⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S35G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨31, 20⟩ ⟨8, 5⟩ ⟨133, 40⟩ supCol3N5S35G0B0.c
      ⟨⟨false, 2811275574335862136⟩, ⟨false, 2811275574335862136⟩⟩ ⟨⟨false, 4535841868467466898⟩, ⟨false, 4535841868467466898⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S35G0B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨1355, 1536⟩, [⟨false, 43576274521014630⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S35G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨31, 20⟩ ⟨8, 5⟩ ⟨133, 40⟩ supCol3N5S35G0B0.c
      ⟨⟨false, 2811275574335862136⟩, ⟨false, 2811275574335862136⟩⟩ ⟨⟨false, 4535841868467466898⟩, ⟨false, 4535841868467466898⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S35G0B0.highPanels =
      [some ⟨⟨1355, 1536⟩, ⟨1023, 1024⟩, [⟨false, 7038052809474836⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S35G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨31, 20⟩ ⟨8, 5⟩ ⟨133, 40⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5, 8⟩ ⟨1, 1⟩ supCol3N5S35G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 53685956043262199⟩, ⟨false, 215652620195739619⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨1355, 1536⟩, [⟨false, 43576274521014630⟩]⟩,
      some ⟨⟨1355, 1536⟩, ⟨1023, 1024⟩, [⟨false, 7038052809474836⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S35G0B0_ok :
    checkSupportSubcellSpec [5] ⟨31, 20⟩ ⟨8, 5⟩ ⟨133, 40⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2811275574335862136⟩ ⟨5, 8⟩ ⟨1, 1⟩ supCol3N5S35G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S35G0B0_bds supCol3N5Sl22_a0_eq supCol3N5Sl22_endN_eq supCol3N5Sl22_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨31, 20⟩ ⟨8, 5⟩ ⟨133, 40⟩ supCol3N5S35G0B0.c ⟨⟨false, 2811275574335862136⟩, ⟨false, 2811275574335862136⟩⟩ ⟨⟨false, 4535841868467466898⟩, ⟨false, 4535841868467466898⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S35G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S35G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨31, 20⟩ ⟨8, 5⟩ ⟨133, 40⟩ supCol3N5S35G0B0.c ⟨⟨false, 2811275574335862136⟩, ⟨false, 2811275574335862136⟩⟩ ⟨⟨false, 4535841868467466898⟩, ⟨false, 4535841868467466898⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S35G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨31, 20⟩ ⟨8, 5⟩ ⟨133, 40⟩ supCol3N5S35G0B0.c ⟨⟨false, 2811275574335862136⟩, ⟨false, 2811275574335862136⟩⟩ ⟨⟨false, 4535841868467466898⟩, ⟨false, 4535841868467466898⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S35G0B0.highPanels)) (congrArg₂ List.append supCol3N5S35G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨31, 20⟩ ⟨8, 5⟩ ⟨133, 40⟩ supCol3N5S35G0B0.c ⟨⟨false, 2811275574335862136⟩, ⟨false, 2811275574335862136⟩⟩ ⟨⟨false, 4535841868467466898⟩, ⟨false, 4535841868467466898⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S35G0B0.highPanels)) (congrArg₂ List.append supCol3N5S35G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨31, 20⟩ ⟨8, 5⟩ ⟨133, 40⟩ supCol3N5S35G0B0.c ⟨⟨false, 2811275574335862136⟩, ⟨false, 2811275574335862136⟩⟩ ⟨⟨false, 4535841868467466898⟩, ⟨false, 4535841868467466898⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S35G0B0.highPanels))) = []))))))
    supCol3N5S35G0B0_fin

private theorem supCol3N5S35G0_ok :
    checkSupportHGroupSpec [5] ⟨31, 20⟩ ⟨8, 5⟩ ⟨133, 40⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2811275574335862136⟩ supCol3N5S35G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S35G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S35G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S35G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip35_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip35 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip35_head supCol3N5Strip35_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S35G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S35G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip36_dbase :
    computeStripDBaseHi supCol3N5Strip36.rhoLo supCol3N5Strip36.rhoHi supCol3N5Strip36.R
      supCol3N5Strip36.bRhoHiHi supCol3N5Strip36.bRhoLoHi supCol3N5Strip36.sRhoLo = some ⟨false, 2858421831071055695⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip36_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip36 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S36G0_head :
    checkSupportHGroupHeader ⟨33, 20⟩ supCol3N5S36G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S36G0B0_bds :
    computeSubcellBounds ⟨8, 5⟩ ⟨33, 20⟩ ⟨7, 2⟩ ⟨812261433, 1000000000⟩ ⟨false, 2858421831071055695⟩
      ⟨30303, 50000⟩ ⟨1, 1⟩ supCol3N5S36G0B0 =
      some (⟨⟨false, 2858421831071055695⟩, ⟨false, 2858421831071055695⟩⟩, ⟨⟨false, 4946753830703752810⟩, ⟨false, 4946753830703752810⟩⟩, ⟨⟨false, 66060204119829568⟩, ⟨false, 66060204119829568⟩⟩, ⟨⟨false, 275975053090799019⟩, ⟨false, 275975053090799019⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S36G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨8, 5⟩ ⟨33, 20⟩ ⟨7, 2⟩ supCol3N5S36G0B0.c
      ⟨⟨false, 2858421831071055695⟩, ⟨false, 2858421831071055695⟩⟩ ⟨⟨false, 4946753830703752810⟩, ⟨false, 4946753830703752810⟩⟩ ⟨⟨false, 66060204119829568⟩, ⟨false, 66060204119829568⟩⟩ ⟨⟨false, 275975053090799019⟩, ⟨false, 275975053090799019⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S36G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨39, 100⟩, [(⟨false, 58684749707060869⟩, ⟨false, 219697808713526277⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S36G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨8, 5⟩ ⟨33, 20⟩ ⟨7, 2⟩ supCol3N5S36G0B0.c
      ⟨⟨false, 2858421831071055695⟩, ⟨false, 2858421831071055695⟩⟩ ⟨⟨false, 4946753830703752810⟩, ⟨false, 4946753830703752810⟩⟩ ⟨⟨false, 66060204119829568⟩, ⟨false, 66060204119829568⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S36G0B0.highPanels =
      [some ⟨⟨39, 100⟩, ⟨1853, 2304⟩, [⟨false, 35587791383896073⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S36G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨8, 5⟩ ⟨33, 20⟩ ⟨7, 2⟩ supCol3N5S36G0B0.c
      ⟨⟨false, 2858421831071055695⟩, ⟨false, 2858421831071055695⟩⟩ ⟨⟨false, 4946753830703752810⟩, ⟨false, 4946753830703752810⟩⟩ ⟨⟨false, 66060204119829568⟩, ⟨false, 66060204119829568⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S36G0B0.highPanels =
      [some ⟨⟨1853, 2304⟩, ⟨1023, 1024⟩, [⟨false, 15990757917744524⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S36G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨8, 5⟩ ⟨33, 20⟩ ⟨7, 2⟩ ⟨812261433, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨30303, 50000⟩ ⟨1, 1⟩ supCol3N5S36G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨39, 100⟩, [(⟨false, 58684749707060869⟩, ⟨false, 219697808713526277⟩)]⟩]
      [some ⟨⟨39, 100⟩, ⟨1853, 2304⟩, [⟨false, 35587791383896073⟩]⟩,
      some ⟨⟨1853, 2304⟩, ⟨1023, 1024⟩, [⟨false, 15990757917744524⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S36G0B0_ok :
    checkSupportSubcellSpec [5] ⟨8, 5⟩ ⟨33, 20⟩ ⟨7, 2⟩ ⟨812261433, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2858421831071055695⟩ ⟨30303, 50000⟩ ⟨1, 1⟩ supCol3N5S36G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S36G0B0_bds supCol3N5Sl22_a0_eq supCol3N5Sl22_endN_eq supCol3N5Sl22_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨8, 5⟩ ⟨33, 20⟩ ⟨7, 2⟩ supCol3N5S36G0B0.c ⟨⟨false, 2858421831071055695⟩, ⟨false, 2858421831071055695⟩⟩ ⟨⟨false, 4946753830703752810⟩, ⟨false, 4946753830703752810⟩⟩ ⟨⟨false, 66060204119829568⟩, ⟨false, 66060204119829568⟩⟩ ⟨⟨false, 275975053090799019⟩, ⟨false, 275975053090799019⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S36G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S36G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨8, 5⟩ ⟨33, 20⟩ ⟨7, 2⟩ supCol3N5S36G0B0.c ⟨⟨false, 2858421831071055695⟩, ⟨false, 2858421831071055695⟩⟩ ⟨⟨false, 4946753830703752810⟩, ⟨false, 4946753830703752810⟩⟩ ⟨⟨false, 66060204119829568⟩, ⟨false, 66060204119829568⟩⟩ ⟨⟨false, 275975053090799019⟩, ⟨false, 275975053090799019⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S36G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨8, 5⟩ ⟨33, 20⟩ ⟨7, 2⟩ supCol3N5S36G0B0.c ⟨⟨false, 2858421831071055695⟩, ⟨false, 2858421831071055695⟩⟩ ⟨⟨false, 4946753830703752810⟩, ⟨false, 4946753830703752810⟩⟩ ⟨⟨false, 66060204119829568⟩, ⟨false, 66060204119829568⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S36G0B0.highPanels)) (congrArg₂ List.append supCol3N5S36G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨8, 5⟩ ⟨33, 20⟩ ⟨7, 2⟩ supCol3N5S36G0B0.c ⟨⟨false, 2858421831071055695⟩, ⟨false, 2858421831071055695⟩⟩ ⟨⟨false, 4946753830703752810⟩, ⟨false, 4946753830703752810⟩⟩ ⟨⟨false, 66060204119829568⟩, ⟨false, 66060204119829568⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S36G0B0.highPanels)) (congrArg₂ List.append supCol3N5S36G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨8, 5⟩ ⟨33, 20⟩ ⟨7, 2⟩ supCol3N5S36G0B0.c ⟨⟨false, 2858421831071055695⟩, ⟨false, 2858421831071055695⟩⟩ ⟨⟨false, 4946753830703752810⟩, ⟨false, 4946753830703752810⟩⟩ ⟨⟨false, 66060204119829568⟩, ⟨false, 66060204119829568⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S36G0B0.highPanels))) = []))))))
    supCol3N5S36G0B0_fin

private theorem supCol3N5S36G0_ok :
    checkSupportHGroupSpec [5] ⟨8, 5⟩ ⟨33, 20⟩ ⟨7, 2⟩ ⟨812261433, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2858421831071055695⟩ supCol3N5S36G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S36G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S36G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S36G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip36_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip36 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip36_head supCol3N5Strip36_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S36G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S36G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip37_dbase :
    computeStripDBaseHi supCol3N5Strip37.rhoLo supCol3N5Strip37.rhoHi supCol3N5Strip37.R
      supCol3N5Strip37.bRhoHiHi supCol3N5Strip37.bRhoLoHi supCol3N5Strip37.sRhoLo = some ⟨false, 2900627011596640679⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip37_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip37 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S37G0_head :
    checkSupportHGroupHeader ⟨17, 10⟩ supCol3N5S37G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S37G0B0_bds :
    computeSubcellBounds ⟨33, 20⟩ ⟨17, 10⟩ ⟨7, 2⟩ ⟨4, 5⟩ ⟨false, 2900627011596640679⟩
      ⟨58823, 100000⟩ ⟨1, 1⟩ supCol3N5S37G0B0 =
      some (⟨⟨false, 2900627011596640679⟩, ⟨false, 2900627011596640679⟩⟩, ⟨⟨false, 5238587086557360952⟩, ⟨false, 5238587086557360952⟩⟩, ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩, ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S37G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨33, 20⟩ ⟨17, 10⟩ ⟨7, 2⟩ supCol3N5S37G0B0.c
      ⟨⟨false, 2900627011596640679⟩, ⟨false, 2900627011596640679⟩⟩ ⟨⟨false, 5238587086557360952⟩, ⟨false, 5238587086557360952⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S37G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨39, 100⟩, [(⟨false, 63771466596000970⟩, ⟨false, 223090081397568227⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S37G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨33, 20⟩ ⟨17, 10⟩ ⟨7, 2⟩ supCol3N5S37G0B0.c
      ⟨⟨false, 2900627011596640679⟩, ⟨false, 2900627011596640679⟩⟩ ⟨⟨false, 5238587086557360952⟩, ⟨false, 5238587086557360952⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S37G0B0.highPanels =
      [some ⟨⟨39, 100⟩, ⟨1237, 1536⟩, [⟨false, 38063201107245252⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S37G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨33, 20⟩ ⟨17, 10⟩ ⟨7, 2⟩ supCol3N5S37G0B0.c
      ⟨⟨false, 2900627011596640679⟩, ⟨false, 2900627011596640679⟩⟩ ⟨⟨false, 5238587086557360952⟩, ⟨false, 5238587086557360952⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S37G0B0.highPanels =
      [some ⟨⟨1237, 1536⟩, ⟨1023, 1024⟩, [⟨false, 15710654892939103⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S37G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨33, 20⟩ ⟨17, 10⟩ ⟨7, 2⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨58823, 100000⟩ ⟨1, 1⟩ supCol3N5S37G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨39, 100⟩, [(⟨false, 63771466596000970⟩, ⟨false, 223090081397568227⟩)]⟩]
      [some ⟨⟨39, 100⟩, ⟨1237, 1536⟩, [⟨false, 38063201107245252⟩]⟩,
      some ⟨⟨1237, 1536⟩, ⟨1023, 1024⟩, [⟨false, 15710654892939103⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S37G0B0_ok :
    checkSupportSubcellSpec [5] ⟨33, 20⟩ ⟨17, 10⟩ ⟨7, 2⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2900627011596640679⟩ ⟨58823, 100000⟩ ⟨1, 1⟩ supCol3N5S37G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S37G0B0_bds supCol3N5Sl22_a0_eq supCol3N5Sl22_endN_eq supCol3N5Sl22_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨33, 20⟩ ⟨17, 10⟩ ⟨7, 2⟩ supCol3N5S37G0B0.c ⟨⟨false, 2900627011596640679⟩, ⟨false, 2900627011596640679⟩⟩ ⟨⟨false, 5238587086557360952⟩, ⟨false, 5238587086557360952⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S37G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S37G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨33, 20⟩ ⟨17, 10⟩ ⟨7, 2⟩ supCol3N5S37G0B0.c ⟨⟨false, 2900627011596640679⟩, ⟨false, 2900627011596640679⟩⟩ ⟨⟨false, 5238587086557360952⟩, ⟨false, 5238587086557360952⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S37G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨33, 20⟩ ⟨17, 10⟩ ⟨7, 2⟩ supCol3N5S37G0B0.c ⟨⟨false, 2900627011596640679⟩, ⟨false, 2900627011596640679⟩⟩ ⟨⟨false, 5238587086557360952⟩, ⟨false, 5238587086557360952⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S37G0B0.highPanels)) (congrArg₂ List.append supCol3N5S37G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨33, 20⟩ ⟨17, 10⟩ ⟨7, 2⟩ supCol3N5S37G0B0.c ⟨⟨false, 2900627011596640679⟩, ⟨false, 2900627011596640679⟩⟩ ⟨⟨false, 5238587086557360952⟩, ⟨false, 5238587086557360952⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S37G0B0.highPanels)) (congrArg₂ List.append supCol3N5S37G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨33, 20⟩ ⟨17, 10⟩ ⟨7, 2⟩ supCol3N5S37G0B0.c ⟨⟨false, 2900627011596640679⟩, ⟨false, 2900627011596640679⟩⟩ ⟨⟨false, 5238587086557360952⟩, ⟨false, 5238587086557360952⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S37G0B0.highPanels))) = []))))))
    supCol3N5S37G0B0_fin

private theorem supCol3N5S37G0_ok :
    checkSupportHGroupSpec [5] ⟨33, 20⟩ ⟨17, 10⟩ ⟨7, 2⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2900627011596640679⟩ supCol3N5S37G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S37G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S37G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S37G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip37_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip37 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip37_head supCol3N5Strip37_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S37G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S37G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip38_dbase :
    computeStripDBaseHi supCol3N5Strip38.rhoLo supCol3N5Strip38.rhoHi supCol3N5Strip38.R
      supCol3N5Strip38.bRhoHiHi supCol3N5Strip38.bRhoLoHi supCol3N5Strip38.sRhoLo = some ⟨false, 2978716822339865020⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip38_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip38 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S38G0_head :
    checkSupportHGroupHeader ⟨14161, 8000⟩ supCol3N5S38G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S38G0B0_bds :
    computeSubcellBounds ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨15, 4⟩ ⟨24477209, 31250000⟩ ⟨false, 2978716822339865020⟩
      ⟨56493, 100000⟩ ⟨1, 1⟩ supCol3N5S38G0B0 =
      some (⟨⟨false, 2978716822339865020⟩, ⟨false, 2978716822339865020⟩⟩, ⟨⟨false, 5866592331348915189⟩, ⟨false, 5866592331348915189⟩⟩, ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩, ⟨⟨false, 305024041663880244⟩, ⟨false, 305024041663880244⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S38G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨15, 4⟩ supCol3N5S38G0B0.c
      ⟨⟨false, 2978716822339865020⟩, ⟨false, 2978716822339865020⟩⟩ ⟨⟨false, 5866592331348915189⟩, ⟨false, 5866592331348915189⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 305024041663880244⟩, ⟨false, 305024041663880244⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S38G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2, 5⟩, [(⟨false, 63652032143211020⟩, ⟨false, 228955527039278917⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S38G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨15, 4⟩ supCol3N5S38G0B0.c
      ⟨⟨false, 2978716822339865020⟩, ⟨false, 2978716822339865020⟩⟩ ⟨⟨false, 5866592331348915189⟩, ⟨false, 5866592331348915189⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S38G0B0.highPanels =
      [some ⟨⟨2, 5⟩, ⟨3721, 4608⟩, [⟨false, 40970912588972566⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S38G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨15, 4⟩ supCol3N5S38G0B0.c
      ⟨⟨false, 2978716822339865020⟩, ⟨false, 2978716822339865020⟩⟩ ⟨⟨false, 5866592331348915189⟩, ⟨false, 5866592331348915189⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S38G0B0.highPanels =
      [some ⟨⟨3721, 4608⟩, ⟨1023, 1024⟩, [⟨false, 15495344949515709⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S38G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨15, 4⟩ ⟨24477209, 31250000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨56493, 100000⟩ ⟨1, 1⟩ supCol3N5S38G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨2, 5⟩, [(⟨false, 63652032143211020⟩, ⟨false, 228955527039278917⟩)]⟩]
      [some ⟨⟨2, 5⟩, ⟨3721, 4608⟩, [⟨false, 40970912588972566⟩]⟩,
      some ⟨⟨3721, 4608⟩, ⟨1023, 1024⟩, [⟨false, 15495344949515709⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S38G0B0_ok :
    checkSupportSubcellSpec [5] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨15, 4⟩ ⟨24477209, 31250000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2978716822339865020⟩ ⟨56493, 100000⟩ ⟨1, 1⟩ supCol3N5S38G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S38G0B0_bds supCol3N5Sl22_a0_eq supCol3N5Sl22_endN_eq supCol3N5Sl22_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨15, 4⟩ supCol3N5S38G0B0.c ⟨⟨false, 2978716822339865020⟩, ⟨false, 2978716822339865020⟩⟩ ⟨⟨false, 5866592331348915189⟩, ⟨false, 5866592331348915189⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 305024041663880244⟩, ⟨false, 305024041663880244⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S38G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S38G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨15, 4⟩ supCol3N5S38G0B0.c ⟨⟨false, 2978716822339865020⟩, ⟨false, 2978716822339865020⟩⟩ ⟨⟨false, 5866592331348915189⟩, ⟨false, 5866592331348915189⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 305024041663880244⟩, ⟨false, 305024041663880244⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S38G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨15, 4⟩ supCol3N5S38G0B0.c ⟨⟨false, 2978716822339865020⟩, ⟨false, 2978716822339865020⟩⟩ ⟨⟨false, 5866592331348915189⟩, ⟨false, 5866592331348915189⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S38G0B0.highPanels)) (congrArg₂ List.append supCol3N5S38G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨15, 4⟩ supCol3N5S38G0B0.c ⟨⟨false, 2978716822339865020⟩, ⟨false, 2978716822339865020⟩⟩ ⟨⟨false, 5866592331348915189⟩, ⟨false, 5866592331348915189⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S38G0B0.highPanels)) (congrArg₂ List.append supCol3N5S38G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨15, 4⟩ supCol3N5S38G0B0.c ⟨⟨false, 2978716822339865020⟩, ⟨false, 2978716822339865020⟩⟩ ⟨⟨false, 5866592331348915189⟩, ⟨false, 5866592331348915189⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S38G0B0.highPanels))) = []))))))
    supCol3N5S38G0B0_fin

private theorem supCol3N5S38G0_ok :
    checkSupportHGroupSpec [5] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨15, 4⟩ ⟨24477209, 31250000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2978716822339865020⟩ supCol3N5S38G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S38G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S38G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S38G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip38_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip38 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip38_head supCol3N5Strip38_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S38G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S38G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip39_dbase :
    computeStripDBaseHi supCol3N5Strip39.rhoLo supCol3N5Strip39.rhoHi supCol3N5Strip39.R
      supCol3N5Strip39.bRhoHiHi supCol3N5Strip39.bRhoLoHi supCol3N5Strip39.sRhoLo = some ⟨false, 3037844811417803428⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip39_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip39 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S39G0_head :
    checkSupportHGroupHeader ⟨7361, 4000⟩ supCol3N5S39G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S39G0B0_bds :
    computeSubcellBounds ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨15, 4⟩ ⟨767070903, 1000000000⟩ ⟨false, 3037844811417803428⟩
      ⟨2717, 5000⟩ ⟨1, 1⟩ supCol3N5S39G0B0 =
      some (⟨⟨false, 3037844811417803428⟩, ⟨false, 3037844811417803428⟩⟩, ⟨⟨false, 6295803390235832939⟩, ⟨false, 6295803390235832939⟩⟩, ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩, ⟨⟨false, 321426615372612568⟩, ⟨false, 321426615372612568⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S39G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨15, 4⟩ supCol3N5S39G0B0.c
      ⟨⟨false, 3037844811417803428⟩, ⟨false, 3037844811417803428⟩⟩ ⟨⟨false, 6295803390235832939⟩, ⟨false, 6295803390235832939⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 321426615372612568⟩, ⟨false, 321426615372612568⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S39G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨41, 100⟩, [(⟨false, 73001493668399666⟩, ⟨false, 233442824283191354⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S39G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨15, 4⟩ supCol3N5S39G0B0.c
      ⟨⟨false, 3037844811417803428⟩, ⟨false, 3037844811417803428⟩⟩ ⟨⟨false, 6295803390235832939⟩, ⟨false, 6295803390235832939⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S39G0B0.highPanels =
      [some ⟨⟨41, 100⟩, ⟨3721, 4608⟩, [⟨false, 42413733588809694⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S39G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨15, 4⟩ supCol3N5S39G0B0.c
      ⟨⟨false, 3037844811417803428⟩, ⟨false, 3037844811417803428⟩⟩ ⟨⟨false, 6295803390235832939⟩, ⟨false, 6295803390235832939⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S39G0B0.highPanels =
      [some ⟨⟨3721, 4608⟩, ⟨1023, 1024⟩, [⟨false, 15618648401866125⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S39G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨15, 4⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2717, 5000⟩ ⟨1, 1⟩ supCol3N5S39G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨41, 100⟩, [(⟨false, 73001493668399666⟩, ⟨false, 233442824283191354⟩)]⟩]
      [some ⟨⟨41, 100⟩, ⟨3721, 4608⟩, [⟨false, 42413733588809694⟩]⟩,
      some ⟨⟨3721, 4608⟩, ⟨1023, 1024⟩, [⟨false, 15618648401866125⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S39G0B0_ok :
    checkSupportSubcellSpec [5] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨15, 4⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3037844811417803428⟩ ⟨2717, 5000⟩ ⟨1, 1⟩ supCol3N5S39G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S39G0B0_bds supCol3N5Sl22_a0_eq supCol3N5Sl22_endN_eq supCol3N5Sl22_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨15, 4⟩ supCol3N5S39G0B0.c ⟨⟨false, 3037844811417803428⟩, ⟨false, 3037844811417803428⟩⟩ ⟨⟨false, 6295803390235832939⟩, ⟨false, 6295803390235832939⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 321426615372612568⟩, ⟨false, 321426615372612568⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S39G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S39G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨15, 4⟩ supCol3N5S39G0B0.c ⟨⟨false, 3037844811417803428⟩, ⟨false, 3037844811417803428⟩⟩ ⟨⟨false, 6295803390235832939⟩, ⟨false, 6295803390235832939⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 321426615372612568⟩, ⟨false, 321426615372612568⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S39G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨15, 4⟩ supCol3N5S39G0B0.c ⟨⟨false, 3037844811417803428⟩, ⟨false, 3037844811417803428⟩⟩ ⟨⟨false, 6295803390235832939⟩, ⟨false, 6295803390235832939⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S39G0B0.highPanels)) (congrArg₂ List.append supCol3N5S39G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨15, 4⟩ supCol3N5S39G0B0.c ⟨⟨false, 3037844811417803428⟩, ⟨false, 3037844811417803428⟩⟩ ⟨⟨false, 6295803390235832939⟩, ⟨false, 6295803390235832939⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S39G0B0.highPanels)) (congrArg₂ List.append supCol3N5S39G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨15, 4⟩ supCol3N5S39G0B0.c ⟨⟨false, 3037844811417803428⟩, ⟨false, 3037844811417803428⟩⟩ ⟨⟨false, 6295803390235832939⟩, ⟨false, 6295803390235832939⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S39G0B0.highPanels))) = []))))))
    supCol3N5S39G0B0_fin

private theorem supCol3N5S39G0_ok :
    checkSupportHGroupSpec [5] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨15, 4⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3037844811417803428⟩ supCol3N5S39G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S39G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S39G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S39G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip39_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip39 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip39_head supCol3N5Strip39_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S39G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S39G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
