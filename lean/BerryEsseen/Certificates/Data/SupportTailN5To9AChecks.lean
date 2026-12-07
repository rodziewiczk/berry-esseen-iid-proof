module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN5To9AData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `5 ≤ n ≤ 9` on `[7361/4000, 3]` — Kernel Verification

Verifies all subcells, `h`-groups, `ρ`-strips, and full cover via modular 16-panel
C++ kernel definitional reduction (`prawitz_kernel_eq_rfl` / `prawitz_kernel_rfl`).
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN5To9A_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9A_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9A_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AStrip00_dbase :
    computeStripDBaseHi supTailN5To9AStrip00.rhoLo supTailN5To9AStrip00.rhoHi supTailN5To9AStrip00.R
      supTailN5To9AStrip00.bRhoHiHi supTailN5To9AStrip00.bRhoLoHi supTailN5To9AStrip00.sRhoLo = some ⟨false, 3135139535105127641⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AStrip00_head :
    checkSupportStripHeader [5, 6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9AStrip00 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS00G0_head :
    checkSupportHGroupHeader ⟨15361, 8000⟩ supTailN5To9AS00G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS00G0B0_bds :
    computeSubcellBounds ⟨7361, 4000⟩ ⟨15361, 8000⟩ ⟨41, 10⟩ ⟨749241453, 1000000000⟩ ⟨false, 3135139535105127641⟩
      ⟨52079, 100000⟩ ⟨1, 1⟩ supTailN5To9AS00G0B0 =
      some (⟨⟨false, 3135139535105127641⟩, ⟨false, 3135139535105127641⟩⟩, ⟨⟨false, 7151234048972067778⟩, ⟨false, 7151234048972067778⟩⟩, ⟨⟨false, 100096557303254800⟩, ⟨false, 100096557303254800⟩⟩, ⟨⟨false, 339710867432930384⟩, ⟨false, 339710867432930384⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS00G0B0_low0 :
    evalSupportLowChunk16 [5, 6, 7, 8, 9] ⟨7361, 4000⟩ ⟨15361, 8000⟩ ⟨41, 10⟩ supTailN5To9AS00G0B0.c
      ⟨⟨false, 3135139535105127641⟩, ⟨false, 3135139535105127641⟩⟩ ⟨⟨false, 7151234048972067778⟩, ⟨false, 7151234048972067778⟩⟩ ⟨⟨false, 100096557303254800⟩, ⟨false, 100096557303254800⟩⟩ ⟨⟨false, 339710867432930384⟩, ⟨false, 339710867432930384⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9AS00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨21, 50⟩, [(⟨false, 71965720852029933⟩, ⟨false, 241705936649264757⟩), (⟨false, 72609877706532412⟩, ⟨false, 225953435605979054⟩), (⟨false, 71993371292139850⟩, ⟨false, 212690021073408623⟩), (⟨false, 70282032838200806⟩, ⟨false, 201387448951525530⟩), (⟨false, 68032505109468917⟩, ⟨false, 191653763410414698⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS00G0B0_high0 :
    evalSupportHighChunk16 [5, 6, 7, 8, 9] ⟨7361, 4000⟩ ⟨15361, 8000⟩ ⟨41, 10⟩ supTailN5To9AS00G0B0.c
      ⟨⟨false, 3135139535105127641⟩, ⟨false, 3135139535105127641⟩⟩ ⟨⟨false, 7151234048972067778⟩, ⟨false, 7151234048972067778⟩⟩ ⟨⟨false, 100096557303254800⟩, ⟨false, 100096557303254800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9AS00G0B0.highPanels =
      [some ⟨⟨21, 50⟩, ⟨7835, 9216⟩, [⟨false, 50269882405803591⟩, ⟨false, 38774577861908256⟩, ⟨false, 30157658447901530⟩, ⟨false, 23663156975326620⟩, ⟨false, 18738620182580565⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS00G0B0_high1 :
    evalSupportHighChunk16 [5, 6, 7, 8, 9] ⟨7361, 4000⟩ ⟨15361, 8000⟩ ⟨41, 10⟩ supTailN5To9AS00G0B0.c
      ⟨⟨false, 3135139535105127641⟩, ⟨false, 3135139535105127641⟩⟩ ⟨⟨false, 7151234048972067778⟩, ⟨false, 7151234048972067778⟩⟩ ⟨⟨false, 100096557303254800⟩, ⟨false, 100096557303254800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN5To9AS00G0B0.highPanels =
      [some ⟨⟨7835, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10272360847282669⟩, ⟨false, 9809736649610434⟩, ⟨false, 9372228651141093⟩, ⟨false, 8958341723676824⟩, ⟨false, 8566674287695651⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5, 6, 7, 8, 9] ⟨7361, 4000⟩ ⟨15361, 8000⟩ ⟨41, 10⟩ ⟨749241453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨52079, 100000⟩ ⟨1, 1⟩ supTailN5To9AS00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨21, 50⟩, [(⟨false, 71965720852029933⟩, ⟨false, 241705936649264757⟩), (⟨false, 72609877706532412⟩, ⟨false, 225953435605979054⟩), (⟨false, 71993371292139850⟩, ⟨false, 212690021073408623⟩), (⟨false, 70282032838200806⟩, ⟨false, 201387448951525530⟩), (⟨false, 68032505109468917⟩, ⟨false, 191653763410414698⟩)]⟩]
      [some ⟨⟨21, 50⟩, ⟨7835, 9216⟩, [⟨false, 50269882405803591⟩, ⟨false, 38774577861908256⟩, ⟨false, 30157658447901530⟩, ⟨false, 23663156975326620⟩, ⟨false, 18738620182580565⟩]⟩,
      some ⟨⟨7835, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10272360847282669⟩, ⟨false, 9809736649610434⟩, ⟨false, 9372228651141093⟩, ⟨false, 8958341723676824⟩, ⟨false, 8566674287695651⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS00G0B0_ok :
    checkSupportSubcellSpec [5, 6, 7, 8, 9] ⟨7361, 4000⟩ ⟨15361, 8000⟩ ⟨41, 10⟩ ⟨749241453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3135139535105127641⟩ ⟨52079, 100000⟩ ⟨1, 1⟩ supTailN5To9AS00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN5To9AS00G0B0_bds supTailN5To9A_a0_eq supTailN5To9A_endN_eq supTailN5To9A_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5, 6, 7, 8, 9] ⟨7361, 4000⟩ ⟨15361, 8000⟩ ⟨41, 10⟩ supTailN5To9AS00G0B0.c ⟨⟨false, 3135139535105127641⟩, ⟨false, 3135139535105127641⟩⟩ ⟨⟨false, 7151234048972067778⟩, ⟨false, 7151234048972067778⟩⟩ ⟨⟨false, 100096557303254800⟩, ⟨false, 100096557303254800⟩⟩ ⟨⟨false, 339710867432930384⟩, ⟨false, 339710867432930384⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9AS00G0B0.lowPanels)) (congrArg₂ List.append supTailN5To9AS00G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5, 6, 7, 8, 9] ⟨7361, 4000⟩ ⟨15361, 8000⟩ ⟨41, 10⟩ supTailN5To9AS00G0B0.c ⟨⟨false, 3135139535105127641⟩, ⟨false, 3135139535105127641⟩⟩ ⟨⟨false, 7151234048972067778⟩, ⟨false, 7151234048972067778⟩⟩ ⟨⟨false, 100096557303254800⟩, ⟨false, 100096557303254800⟩⟩ ⟨⟨false, 339710867432930384⟩, ⟨false, 339710867432930384⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN5To9AS00G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5, 6, 7, 8, 9] ⟨7361, 4000⟩ ⟨15361, 8000⟩ ⟨41, 10⟩ supTailN5To9AS00G0B0.c ⟨⟨false, 3135139535105127641⟩, ⟨false, 3135139535105127641⟩⟩ ⟨⟨false, 7151234048972067778⟩, ⟨false, 7151234048972067778⟩⟩ ⟨⟨false, 100096557303254800⟩, ⟨false, 100096557303254800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9AS00G0B0.highPanels)) (congrArg₂ List.append supTailN5To9AS00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5, 6, 7, 8, 9] ⟨7361, 4000⟩ ⟨15361, 8000⟩ ⟨41, 10⟩ supTailN5To9AS00G0B0.c ⟨⟨false, 3135139535105127641⟩, ⟨false, 3135139535105127641⟩⟩ ⟨⟨false, 7151234048972067778⟩, ⟨false, 7151234048972067778⟩⟩ ⟨⟨false, 100096557303254800⟩, ⟨false, 100096557303254800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN5To9AS00G0B0.highPanels)) (congrArg₂ List.append supTailN5To9AS00G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5, 6, 7, 8, 9] ⟨7361, 4000⟩ ⟨15361, 8000⟩ ⟨41, 10⟩ supTailN5To9AS00G0B0.c ⟨⟨false, 3135139535105127641⟩, ⟨false, 3135139535105127641⟩⟩ ⟨⟨false, 7151234048972067778⟩, ⟨false, 7151234048972067778⟩⟩ ⟨⟨false, 100096557303254800⟩, ⟨false, 100096557303254800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN5To9AS00G0B0.highPanels))) = []))))))
    supTailN5To9AS00G0B0_fin

private theorem supTailN5To9AS00G0_ok :
    checkSupportHGroupSpec [5, 6, 7, 8, 9] ⟨7361, 4000⟩ ⟨15361, 8000⟩ ⟨41, 10⟩ ⟨749241453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3135139535105127641⟩ supTailN5To9AS00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN5To9AS00G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN5To9AS00G0B0] at hsc
  cases hsc with
  | head => exact supTailN5To9AS00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN5To9AStrip00_ok :
    checkSupportStripSpec [5, 6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9AStrip00 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN5To9AStrip00_head supTailN5To9AStrip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN5To9AS00G0] at hgrp
  cases hgrp with
  | head => exact supTailN5To9AS00G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN5To9AStrip01_dbase :
    computeStripDBaseHi supTailN5To9AStrip01.rhoLo supTailN5To9AStrip01.rhoHi supTailN5To9AStrip01.R
      supTailN5To9AStrip01.bRhoHiHi supTailN5To9AStrip01.bRhoLoHi supTailN5To9AStrip01.sRhoLo = some ⟨false, 3202299674627319723⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AStrip01_head :
    checkSupportStripHeader [5, 6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9AStrip01 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS01G0_head :
    checkSupportHGroupHeader ⟨2, 1⟩ supTailN5To9AS01G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS01G0B0_bds :
    computeSubcellBounds ⟨15361, 8000⟩ ⟨2, 1⟩ ⟨41, 10⟩ ⟨732050807, 1000000000⟩ ⟨false, 3202299674627319723⟩
      ⟨1, 2⟩ ⟨1, 1⟩ supTailN5To9AS01G0B0 =
      some (⟨⟨false, 3202299674627319723⟩, ⟨false, 3202299674627319723⟩⟩, ⟨⟨false, 7671940707829475206⟩, ⟨false, 7671940707829475206⟩⟩, ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩, ⟨⟨false, 357638118159806345⟩, ⟨false, 357638118159806345⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS01G0B0_low0 :
    evalSupportLowChunk16 [5, 6, 7, 8, 9] ⟨15361, 8000⟩ ⟨2, 1⟩ ⟨41, 10⟩ supTailN5To9AS01G0B0.c
      ⟨⟨false, 3202299674627319723⟩, ⟨false, 3202299674627319723⟩⟩ ⟨⟨false, 7671940707829475206⟩, ⟨false, 7671940707829475206⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 357638118159806345⟩, ⟨false, 357638118159806345⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9AS01G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨21, 50⟩, [(⟨false, 75346142860105197⟩, ⟨false, 243649680637891525⟩), (⟨false, 76311858429878808⟩, ⟨false, 227908073860009451⟩), (⟨false, 75892421332565920⟩, ⟨false, 214624140717456460⟩), (⟨false, 74180246553982411⟩, ⟨false, 203283792278104485⟩), (⟨false, 71889100925568457⟩, ⟨false, 193500158095679314⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS01G0B0_high0 :
    evalSupportHighChunk16 [5, 6, 7, 8, 9] ⟨15361, 8000⟩ ⟨2, 1⟩ ⟨41, 10⟩ supTailN5To9AS01G0B0.c
      ⟨⟨false, 3202299674627319723⟩, ⟨false, 3202299674627319723⟩⟩ ⟨⟨false, 7671940707829475206⟩, ⟨false, 7671940707829475206⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9AS01G0B0.highPanels =
      [some ⟨⟨21, 50⟩, ⟨867, 1024⟩, [⟨false, 54508614379248844⟩, ⟨false, 42667412421601477⟩, ⟨false, 33645224478624065⟩, ⟨false, 26737455172436024⟩, ⟨false, 21418794863419346⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS01G0B0_high1 :
    evalSupportHighChunk16 [5, 6, 7, 8, 9] ⟨15361, 8000⟩ ⟨2, 1⟩ ⟨41, 10⟩ supTailN5To9AS01G0B0.c
      ⟨⟨false, 3202299674627319723⟩, ⟨false, 3202299674627319723⟩⟩ ⟨⟨false, 7671940707829475206⟩, ⟨false, 7671940707829475206⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN5To9AS01G0B0.highPanels =
      [some ⟨⟨867, 1024⟩, ⟨1023, 1024⟩, [⟨false, 11077975281587069⟩, ⟨false, 10639593548660037⟩, ⟨false, 10222619107739138⟩, ⟨false, 9825901011485037⟩, ⟨false, 9448353371374532⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS01G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5, 6, 7, 8, 9] ⟨15361, 8000⟩ ⟨2, 1⟩ ⟨41, 10⟩ ⟨732050807, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨1, 2⟩ ⟨1, 1⟩ supTailN5To9AS01G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨21, 50⟩, [(⟨false, 75346142860105197⟩, ⟨false, 243649680637891525⟩), (⟨false, 76311858429878808⟩, ⟨false, 227908073860009451⟩), (⟨false, 75892421332565920⟩, ⟨false, 214624140717456460⟩), (⟨false, 74180246553982411⟩, ⟨false, 203283792278104485⟩), (⟨false, 71889100925568457⟩, ⟨false, 193500158095679314⟩)]⟩]
      [some ⟨⟨21, 50⟩, ⟨867, 1024⟩, [⟨false, 54508614379248844⟩, ⟨false, 42667412421601477⟩, ⟨false, 33645224478624065⟩, ⟨false, 26737455172436024⟩, ⟨false, 21418794863419346⟩]⟩,
      some ⟨⟨867, 1024⟩, ⟨1023, 1024⟩, [⟨false, 11077975281587069⟩, ⟨false, 10639593548660037⟩, ⟨false, 10222619107739138⟩, ⟨false, 9825901011485037⟩, ⟨false, 9448353371374532⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS01G0B0_ok :
    checkSupportSubcellSpec [5, 6, 7, 8, 9] ⟨15361, 8000⟩ ⟨2, 1⟩ ⟨41, 10⟩ ⟨732050807, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3202299674627319723⟩ ⟨1, 2⟩ ⟨1, 1⟩ supTailN5To9AS01G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN5To9AS01G0B0_bds supTailN5To9A_a0_eq supTailN5To9A_endN_eq supTailN5To9A_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5, 6, 7, 8, 9] ⟨15361, 8000⟩ ⟨2, 1⟩ ⟨41, 10⟩ supTailN5To9AS01G0B0.c ⟨⟨false, 3202299674627319723⟩, ⟨false, 3202299674627319723⟩⟩ ⟨⟨false, 7671940707829475206⟩, ⟨false, 7671940707829475206⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 357638118159806345⟩, ⟨false, 357638118159806345⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9AS01G0B0.lowPanels)) (congrArg₂ List.append supTailN5To9AS01G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5, 6, 7, 8, 9] ⟨15361, 8000⟩ ⟨2, 1⟩ ⟨41, 10⟩ supTailN5To9AS01G0B0.c ⟨⟨false, 3202299674627319723⟩, ⟨false, 3202299674627319723⟩⟩ ⟨⟨false, 7671940707829475206⟩, ⟨false, 7671940707829475206⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 357638118159806345⟩, ⟨false, 357638118159806345⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN5To9AS01G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5, 6, 7, 8, 9] ⟨15361, 8000⟩ ⟨2, 1⟩ ⟨41, 10⟩ supTailN5To9AS01G0B0.c ⟨⟨false, 3202299674627319723⟩, ⟨false, 3202299674627319723⟩⟩ ⟨⟨false, 7671940707829475206⟩, ⟨false, 7671940707829475206⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9AS01G0B0.highPanels)) (congrArg₂ List.append supTailN5To9AS01G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5, 6, 7, 8, 9] ⟨15361, 8000⟩ ⟨2, 1⟩ ⟨41, 10⟩ supTailN5To9AS01G0B0.c ⟨⟨false, 3202299674627319723⟩, ⟨false, 3202299674627319723⟩⟩ ⟨⟨false, 7671940707829475206⟩, ⟨false, 7671940707829475206⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN5To9AS01G0B0.highPanels)) (congrArg₂ List.append supTailN5To9AS01G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5, 6, 7, 8, 9] ⟨15361, 8000⟩ ⟨2, 1⟩ ⟨41, 10⟩ supTailN5To9AS01G0B0.c ⟨⟨false, 3202299674627319723⟩, ⟨false, 3202299674627319723⟩⟩ ⟨⟨false, 7671940707829475206⟩, ⟨false, 7671940707829475206⟩⟩ ⟨⟨false, 110939923533219177⟩, ⟨false, 110939923533219177⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN5To9AS01G0B0.highPanels))) = []))))))
    supTailN5To9AS01G0B0_fin

private theorem supTailN5To9AS01G0_ok :
    checkSupportHGroupSpec [5, 6, 7, 8, 9] ⟨15361, 8000⟩ ⟨2, 1⟩ ⟨41, 10⟩ ⟨732050807, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3202299674627319723⟩ supTailN5To9AS01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN5To9AS01G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN5To9AS01G0B0] at hsc
  cases hsc with
  | head => exact supTailN5To9AS01G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN5To9AStrip01_ok :
    checkSupportStripSpec [5, 6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9AStrip01 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN5To9AStrip01_head supTailN5To9AStrip01_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN5To9AS01G0] at hgrp
  cases hgrp with
  | head => exact supTailN5To9AS01G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN5To9AStrip02_dbase :
    computeStripDBaseHi supTailN5To9AStrip02.rhoLo supTailN5To9AStrip02.rhoHi supTailN5To9AStrip02.R
      supTailN5To9AStrip02.bRhoHiHi supTailN5To9AStrip02.bRhoLoHi supTailN5To9AStrip02.sRhoLo = some ⟨false, 3362687803896476245⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AStrip02_head :
    checkSupportStripHeader [5, 6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9AStrip02 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS02G0_head :
    checkSupportHGroupHeader ⟨17, 8⟩ supTailN5To9AS02G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS02G0B0_bds :
    computeSubcellBounds ⟨2, 1⟩ ⟨17, 8⟩ ⟨9, 2⟩ ⟨353185731, 500000000⟩ ⟨false, 3362687803896476245⟩
      ⟨23529, 50000⟩ ⟨1, 1⟩ supTailN5To9AS02G0B0 =
      some (⟨⟨false, 3362687803896476245⟩, ⟨false, 3362687803896476245⟩⟩, ⟨⟨false, 8999993495337199234⟩, ⟨false, 8999993495337199234⟩⟩, ⟨⟨false, 128636075409663242⟩, ⟨false, 128636075409663242⟩⟩, ⟨⟨false, 385106865179041926⟩, ⟨false, 385106865179041926⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS02G0B0_low0 :
    evalSupportLowChunk16 [5, 6, 7, 8, 9] ⟨2, 1⟩ ⟨17, 8⟩ ⟨9, 2⟩ supTailN5To9AS02G0B0.c
      ⟨⟨false, 3362687803896476245⟩, ⟨false, 3362687803896476245⟩⟩ ⟨⟨false, 8999993495337199234⟩, ⟨false, 8999993495337199234⟩⟩ ⟨⟨false, 128636075409663242⟩, ⟨false, 128636075409663242⟩⟩ ⟨⟨false, 385106865179041926⟩, ⟨false, 385106865179041926⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9AS02G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨21, 50⟩, [(⟨false, 71249977902188647⟩, ⟨false, 255606221107217684⟩), (⟨false, 73129875413032471⟩, ⟨false, 240023487564942281⟩), (⟨false, 73483420461276739⟩, ⟨false, 226684618058696805⟩), (⟨false, 72833513539972560⟩, ⟨false, 215162769931633541⟩), (⟨false, 71477131058093263⟩, ⟨false, 205122190108252629⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS02G0B0_high0 :
    evalSupportHighChunk16 [5, 6, 7, 8, 9] ⟨2, 1⟩ ⟨17, 8⟩ ⟨9, 2⟩ supTailN5To9AS02G0B0.c
      ⟨⟨false, 3362687803896476245⟩, ⟨false, 3362687803896476245⟩⟩ ⟨⟨false, 8999993495337199234⟩, ⟨false, 8999993495337199234⟩⟩ ⟨⟨false, 128636075409663242⟩, ⟨false, 128636075409663242⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9AS02G0B0.highPanels =
      [some ⟨⟨21, 50⟩, ⟨7867, 9216⟩, [⟨false, 62631479906792885⟩, ⟨false, 50001246608048921⟩, ⟨false, 40111333607648558⟩, ⟨false, 32344762968789391⟩, ⟨false, 26227958053304873⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS02G0B0_high1 :
    evalSupportHighChunk16 [5, 6, 7, 8, 9] ⟨2, 1⟩ ⟨17, 8⟩ ⟨9, 2⟩ supTailN5To9AS02G0B0.c
      ⟨⟨false, 3362687803896476245⟩, ⟨false, 3362687803896476245⟩⟩ ⟨⟨false, 8999993495337199234⟩, ⟨false, 8999993495337199234⟩⟩ ⟨⟨false, 128636075409663242⟩, ⟨false, 128636075409663242⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN5To9AS02G0B0.highPanels =
      [some ⟨⟨7867, 9216⟩, ⟨1023, 1024⟩, [⟨false, 9885540800478494⟩, ⟨false, 9454095824888989⟩, ⟨false, 9044698115040492⟩, ⟨false, 8656122231997971⟩, ⟨false, 8287214172136160⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS02G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5, 6, 7, 8, 9] ⟨2, 1⟩ ⟨17, 8⟩ ⟨9, 2⟩ ⟨353185731, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨23529, 50000⟩ ⟨1, 1⟩ supTailN5To9AS02G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨21, 50⟩, [(⟨false, 71249977902188647⟩, ⟨false, 255606221107217684⟩), (⟨false, 73129875413032471⟩, ⟨false, 240023487564942281⟩), (⟨false, 73483420461276739⟩, ⟨false, 226684618058696805⟩), (⟨false, 72833513539972560⟩, ⟨false, 215162769931633541⟩), (⟨false, 71477131058093263⟩, ⟨false, 205122190108252629⟩)]⟩]
      [some ⟨⟨21, 50⟩, ⟨7867, 9216⟩, [⟨false, 62631479906792885⟩, ⟨false, 50001246608048921⟩, ⟨false, 40111333607648558⟩, ⟨false, 32344762968789391⟩, ⟨false, 26227958053304873⟩]⟩,
      some ⟨⟨7867, 9216⟩, ⟨1023, 1024⟩, [⟨false, 9885540800478494⟩, ⟨false, 9454095824888989⟩, ⟨false, 9044698115040492⟩, ⟨false, 8656122231997971⟩, ⟨false, 8287214172136160⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS02G0B0_ok :
    checkSupportSubcellSpec [5, 6, 7, 8, 9] ⟨2, 1⟩ ⟨17, 8⟩ ⟨9, 2⟩ ⟨353185731, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3362687803896476245⟩ ⟨23529, 50000⟩ ⟨1, 1⟩ supTailN5To9AS02G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN5To9AS02G0B0_bds supTailN5To9A_a0_eq supTailN5To9A_endN_eq supTailN5To9A_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5, 6, 7, 8, 9] ⟨2, 1⟩ ⟨17, 8⟩ ⟨9, 2⟩ supTailN5To9AS02G0B0.c ⟨⟨false, 3362687803896476245⟩, ⟨false, 3362687803896476245⟩⟩ ⟨⟨false, 8999993495337199234⟩, ⟨false, 8999993495337199234⟩⟩ ⟨⟨false, 128636075409663242⟩, ⟨false, 128636075409663242⟩⟩ ⟨⟨false, 385106865179041926⟩, ⟨false, 385106865179041926⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9AS02G0B0.lowPanels)) (congrArg₂ List.append supTailN5To9AS02G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5, 6, 7, 8, 9] ⟨2, 1⟩ ⟨17, 8⟩ ⟨9, 2⟩ supTailN5To9AS02G0B0.c ⟨⟨false, 3362687803896476245⟩, ⟨false, 3362687803896476245⟩⟩ ⟨⟨false, 8999993495337199234⟩, ⟨false, 8999993495337199234⟩⟩ ⟨⟨false, 128636075409663242⟩, ⟨false, 128636075409663242⟩⟩ ⟨⟨false, 385106865179041926⟩, ⟨false, 385106865179041926⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN5To9AS02G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5, 6, 7, 8, 9] ⟨2, 1⟩ ⟨17, 8⟩ ⟨9, 2⟩ supTailN5To9AS02G0B0.c ⟨⟨false, 3362687803896476245⟩, ⟨false, 3362687803896476245⟩⟩ ⟨⟨false, 8999993495337199234⟩, ⟨false, 8999993495337199234⟩⟩ ⟨⟨false, 128636075409663242⟩, ⟨false, 128636075409663242⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9AS02G0B0.highPanels)) (congrArg₂ List.append supTailN5To9AS02G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5, 6, 7, 8, 9] ⟨2, 1⟩ ⟨17, 8⟩ ⟨9, 2⟩ supTailN5To9AS02G0B0.c ⟨⟨false, 3362687803896476245⟩, ⟨false, 3362687803896476245⟩⟩ ⟨⟨false, 8999993495337199234⟩, ⟨false, 8999993495337199234⟩⟩ ⟨⟨false, 128636075409663242⟩, ⟨false, 128636075409663242⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN5To9AS02G0B0.highPanels)) (congrArg₂ List.append supTailN5To9AS02G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5, 6, 7, 8, 9] ⟨2, 1⟩ ⟨17, 8⟩ ⟨9, 2⟩ supTailN5To9AS02G0B0.c ⟨⟨false, 3362687803896476245⟩, ⟨false, 3362687803896476245⟩⟩ ⟨⟨false, 8999993495337199234⟩, ⟨false, 8999993495337199234⟩⟩ ⟨⟨false, 128636075409663242⟩, ⟨false, 128636075409663242⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN5To9AS02G0B0.highPanels))) = []))))))
    supTailN5To9AS02G0B0_fin

private theorem supTailN5To9AS02G0_ok :
    checkSupportHGroupSpec [5, 6, 7, 8, 9] ⟨2, 1⟩ ⟨17, 8⟩ ⟨9, 2⟩ ⟨353185731, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3362687803896476245⟩ supTailN5To9AS02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN5To9AS02G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN5To9AS02G0B0] at hsc
  cases hsc with
  | head => exact supTailN5To9AS02G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN5To9AStrip02_ok :
    checkSupportStripSpec [5, 6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9AStrip02 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN5To9AStrip02_head supTailN5To9AStrip02_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN5To9AS02G0] at hgrp
  cases hgrp with
  | head => exact supTailN5To9AS02G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN5To9AStrip03_dbase :
    computeStripDBaseHi supTailN5To9AStrip03.rhoLo supTailN5To9AStrip03.rhoHi supTailN5To9AStrip03.R
      supTailN5To9AStrip03.bRhoHiHi supTailN5To9AStrip03.bRhoLoHi supTailN5To9AStrip03.sRhoLo = some ⟨false, 3467771827891147699⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AStrip03_head :
    checkSupportStripHeader [5, 6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9AStrip03 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS03G0_head :
    checkSupportHGroupHeader ⟨9, 4⟩ supTailN5To9AS03G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS03G0B0_bds :
    computeSubcellBounds ⟨17, 8⟩ ⟨9, 4⟩ ⟨9, 2⟩ ⟨170526009, 250000000⟩ ⟨false, 3467771827891147699⟩
      ⟨11111, 25000⟩ ⟨1, 1⟩ supTailN5To9AS03G0B0 =
      some (⟨⟨false, 3467771827891147699⟩, ⟨false, 3467771827891147699⟩⟩, ⟨⟨false, 9871890383196127263⟩, ⟨false, 9871890383196127263⟩⟩, ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩, ⟨⟨false, 411999603820123934⟩, ⟨false, 411999603820123934⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS03G0B0_low0 :
    evalSupportLowChunk16 [5, 6, 7, 8, 9] ⟨17, 8⟩ ⟨9, 4⟩ ⟨9, 2⟩ supTailN5To9AS03G0B0.c
      ⟨⟨false, 3467771827891147699⟩, ⟨false, 3467771827891147699⟩⟩ ⟨⟨false, 9871890383196127263⟩, ⟨false, 9871890383196127263⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 411999603820123934⟩, ⟨false, 411999603820123934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9AS03G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 68024122117881235⟩, ⟨false, 249902411836015019⟩), (⟨false, 71988156071721815⟩, ⟨false, 235955284065263572⟩), (⟨false, 74481091193881432⟩, ⟨false, 223792697536365613⟩), (⟨false, 75910656603483971⟩, ⟨false, 213116135601484521⟩), (⟨false, 76585608478192092⟩, ⟨false, 203685360279171347⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS03G0B0_high0 :
    evalSupportHighChunk16 [5, 6, 7, 8, 9] ⟨17, 8⟩ ⟨9, 4⟩ ⟨9, 2⟩ supTailN5To9AS03G0B0.c
      ⟨⟨false, 3467771827891147699⟩, ⟨false, 3467771827891147699⟩⟩ ⟨⟨false, 9871890383196127263⟩, ⟨false, 9871890383196127263⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9AS03G0B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨2593, 3072⟩, [⟨false, 82372985201634562⟩, ⟨false, 67211776198299094⟩, ⟨false, 55063289406320953⟩, ⟨false, 45303388493613605⟩, ⟨false, 37442296280273959⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS03G0B0_high1 :
    evalSupportHighChunk16 [5, 6, 7, 8, 9] ⟨17, 8⟩ ⟨9, 4⟩ ⟨9, 2⟩ supTailN5To9AS03G0B0.c
      ⟨⟨false, 3467771827891147699⟩, ⟨false, 3467771827891147699⟩⟩ ⟨⟨false, 9871890383196127263⟩, ⟨false, 9871890383196127263⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN5To9AS03G0B0.highPanels =
      [some ⟨⟨2593, 3072⟩, ⟨1023, 1024⟩, [⟨false, 12004175344582056⟩, ⟨false, 11632043489813407⟩, ⟨false, 11274430575924290⟩, ⟨false, 10930711913628141⟩, ⟨false, 10600291048912765⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS03G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5, 6, 7, 8, 9] ⟨17, 8⟩ ⟨9, 4⟩ ⟨9, 2⟩ ⟨170526009, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨11111, 25000⟩ ⟨1, 1⟩ supTailN5To9AS03G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 68024122117881235⟩, ⟨false, 249902411836015019⟩), (⟨false, 71988156071721815⟩, ⟨false, 235955284065263572⟩), (⟨false, 74481091193881432⟩, ⟨false, 223792697536365613⟩), (⟨false, 75910656603483971⟩, ⟨false, 213116135601484521⟩), (⟨false, 76585608478192092⟩, ⟨false, 203685360279171347⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨2593, 3072⟩, [⟨false, 82372985201634562⟩, ⟨false, 67211776198299094⟩, ⟨false, 55063289406320953⟩, ⟨false, 45303388493613605⟩, ⟨false, 37442296280273959⟩]⟩,
      some ⟨⟨2593, 3072⟩, ⟨1023, 1024⟩, [⟨false, 12004175344582056⟩, ⟨false, 11632043489813407⟩, ⟨false, 11274430575924290⟩, ⟨false, 10930711913628141⟩, ⟨false, 10600291048912765⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS03G0B0_ok :
    checkSupportSubcellSpec [5, 6, 7, 8, 9] ⟨17, 8⟩ ⟨9, 4⟩ ⟨9, 2⟩ ⟨170526009, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3467771827891147699⟩ ⟨11111, 25000⟩ ⟨1, 1⟩ supTailN5To9AS03G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN5To9AS03G0B0_bds supTailN5To9A_a0_eq supTailN5To9A_endN_eq supTailN5To9A_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5, 6, 7, 8, 9] ⟨17, 8⟩ ⟨9, 4⟩ ⟨9, 2⟩ supTailN5To9AS03G0B0.c ⟨⟨false, 3467771827891147699⟩, ⟨false, 3467771827891147699⟩⟩ ⟨⟨false, 9871890383196127263⟩, ⟨false, 9871890383196127263⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 411999603820123934⟩, ⟨false, 411999603820123934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9AS03G0B0.lowPanels)) (congrArg₂ List.append supTailN5To9AS03G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5, 6, 7, 8, 9] ⟨17, 8⟩ ⟨9, 4⟩ ⟨9, 2⟩ supTailN5To9AS03G0B0.c ⟨⟨false, 3467771827891147699⟩, ⟨false, 3467771827891147699⟩⟩ ⟨⟨false, 9871890383196127263⟩, ⟨false, 9871890383196127263⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 411999603820123934⟩, ⟨false, 411999603820123934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN5To9AS03G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5, 6, 7, 8, 9] ⟨17, 8⟩ ⟨9, 4⟩ ⟨9, 2⟩ supTailN5To9AS03G0B0.c ⟨⟨false, 3467771827891147699⟩, ⟨false, 3467771827891147699⟩⟩ ⟨⟨false, 9871890383196127263⟩, ⟨false, 9871890383196127263⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9AS03G0B0.highPanels)) (congrArg₂ List.append supTailN5To9AS03G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5, 6, 7, 8, 9] ⟨17, 8⟩ ⟨9, 4⟩ ⟨9, 2⟩ supTailN5To9AS03G0B0.c ⟨⟨false, 3467771827891147699⟩, ⟨false, 3467771827891147699⟩⟩ ⟨⟨false, 9871890383196127263⟩, ⟨false, 9871890383196127263⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN5To9AS03G0B0.highPanels)) (congrArg₂ List.append supTailN5To9AS03G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5, 6, 7, 8, 9] ⟨17, 8⟩ ⟨9, 4⟩ ⟨9, 2⟩ supTailN5To9AS03G0B0.c ⟨⟨false, 3467771827891147699⟩, ⟨false, 3467771827891147699⟩⟩ ⟨⟨false, 9871890383196127263⟩, ⟨false, 9871890383196127263⟩⟩ ⟨⟨false, 147229167701076642⟩, ⟨false, 147229167701076642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN5To9AS03G0B0.highPanels))) = []))))))
    supTailN5To9AS03G0B0_fin

private theorem supTailN5To9AS03G0_ok :
    checkSupportHGroupSpec [5, 6, 7, 8, 9] ⟨17, 8⟩ ⟨9, 4⟩ ⟨9, 2⟩ ⟨170526009, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3467771827891147699⟩ supTailN5To9AS03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN5To9AS03G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN5To9AS03G0B0] at hsc
  cases hsc with
  | head => exact supTailN5To9AS03G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN5To9AStrip03_ok :
    checkSupportStripSpec [5, 6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9AStrip03 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN5To9AStrip03_head supTailN5To9AStrip03_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN5To9AS03G0] at hgrp
  cases hgrp with
  | head => exact supTailN5To9AS03G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN5To9AStrip04_dbase :
    computeStripDBaseHi supTailN5To9AStrip04.rhoLo supTailN5To9AStrip04.rhoHi supTailN5To9AStrip04.R
      supTailN5To9AStrip04.bRhoHiHi supTailN5To9AStrip04.bRhoLoHi supTailN5To9AStrip04.sRhoLo = some ⟨false, 3765965165846313522⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AStrip04_head :
    checkSupportStripHeader [5, 6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9AStrip04 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS04G0_head :
    checkSupportHGroupHeader ⟨5, 2⟩ supTailN5To9AS04G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS04G0B0_bds :
    computeSubcellBounds ⟨9, 4⟩ ⟨5, 2⟩ ⟨49, 10⟩ ⟨39841163, 62500000⟩ ⟨false, 3765965165846313522⟩
      ⟨2, 5⟩ ⟨1, 1⟩ supTailN5To9AS04G0B0 =
      some (⟨⟨false, 3765965165846313522⟩, ⟨false, 3765965165846313522⟩⟩, ⟨⟨false, 12301031942208053440⟩, ⟨false, 12301031942208053440⟩⟩, ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩, ⟨⟨false, 464505069819181890⟩, ⟨false, 464505069819181890⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS04G0B0_low0 :
    evalSupportLowChunk16 [5, 6, 7, 8, 9] ⟨9, 4⟩ ⟨5, 2⟩ ⟨49, 10⟩ supTailN5To9AS04G0B0.c
      ⟨⟨false, 3765965165846313522⟩, ⟨false, 3765965165846313522⟩⟩ ⟨⟨false, 12301031942208053440⟩, ⟨false, 12301031942208053440⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 464505069819181890⟩, ⟨false, 464505069819181890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9AS04G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6813, 25600⟩, [(⟨false, 25137635997894357⟩, ⟨false, 224333867497503665⟩), (⟨false, 28237842149192793⟩, ⟨false, 217235112216488327⟩), (⟨false, 30868434395238802⟩, ⟨false, 210591831702754492⟩), (⟨false, 33087273151227039⟩, ⟨false, 204368566492211164⟩), (⟨false, 34946435869203821⟩, ⟨false, 198531699946304218⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS04G0B0_low1 :
    evalSupportLowChunk16 [5, 6, 7, 8, 9] ⟨9, 4⟩ ⟨5, 2⟩ ⟨49, 10⟩ supTailN5To9AS04G0B0.c
      ⟨⟨false, 3765965165846313522⟩, ⟨false, 3765965165846313522⟩⟩ ⟨⟨false, 12301031942208053440⟩, ⟨false, 12301031942208053440⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 464505069819181890⟩, ⟨false, 464505069819181890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN5To9AS04G0B0.lowPanels =
      [some ⟨⟨6813, 25600⟩, ⟨19, 50⟩, [(⟨false, 34446212162599686⟩, ⟨false, 38349217124880924⟩), (⟨false, 35178039360527079⟩, ⟨false, 32142819663427290⟩), (⟨false, 34943952953917367⟩, ⟨false, 26976400781112118⟩), (⟨false, 34024870577804769⟩, ⟨false, 22669824100856268⟩), (⟨false, 32642492838744017⟩, ⟨false, 19075121559793890⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS04G0B0_high0 :
    evalSupportHighChunk16 [5, 6, 7, 8, 9] ⟨9, 4⟩ ⟨5, 2⟩ ⟨49, 10⟩ supTailN5To9AS04G0B0.c
      ⟨⟨false, 3765965165846313522⟩, ⟨false, 3765965165846313522⟩⟩ ⟨⟨false, 12301031942208053440⟩, ⟨false, 12301031942208053440⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9AS04G0B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨207, 256⟩, [⟨false, 93929709396360589⟩, ⟨false, 78666344189388456⟩, ⟨false, 65984980205571672⟩, ⟨false, 55437128018990752⟩, ⟨false, 46653450214834268⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS04G0B0_high1 :
    evalSupportHighChunk16 [5, 6, 7, 8, 9] ⟨9, 4⟩ ⟨5, 2⟩ ⟨49, 10⟩ supTailN5To9AS04G0B0.c
      ⟨⟨false, 3765965165846313522⟩, ⟨false, 3765965165846313522⟩⟩ ⟨⟨false, 12301031942208053440⟩, ⟨false, 12301031942208053440⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN5To9AS04G0B0.highPanels =
      [some ⟨⟨207, 256⟩, ⟨1023, 1024⟩, [⟨false, 17358686041431215⟩, ⟨false, 16678515886018706⟩, ⟨false, 16031736557563560⟩, ⟨false, 15416533159566829⟩, ⟨false, 14831194956449195⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS04G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5, 6, 7, 8, 9] ⟨9, 4⟩ ⟨5, 2⟩ ⟨49, 10⟩ ⟨39841163, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2, 5⟩ ⟨1, 1⟩ supTailN5To9AS04G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6813, 25600⟩, [(⟨false, 25137635997894357⟩, ⟨false, 224333867497503665⟩), (⟨false, 28237842149192793⟩, ⟨false, 217235112216488327⟩), (⟨false, 30868434395238802⟩, ⟨false, 210591831702754492⟩), (⟨false, 33087273151227039⟩, ⟨false, 204368566492211164⟩), (⟨false, 34946435869203821⟩, ⟨false, 198531699946304218⟩)]⟩,
      some ⟨⟨6813, 25600⟩, ⟨19, 50⟩, [(⟨false, 34446212162599686⟩, ⟨false, 38349217124880924⟩), (⟨false, 35178039360527079⟩, ⟨false, 32142819663427290⟩), (⟨false, 34943952953917367⟩, ⟨false, 26976400781112118⟩), (⟨false, 34024870577804769⟩, ⟨false, 22669824100856268⟩), (⟨false, 32642492838744017⟩, ⟨false, 19075121559793890⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨207, 256⟩, [⟨false, 93929709396360589⟩, ⟨false, 78666344189388456⟩, ⟨false, 65984980205571672⟩, ⟨false, 55437128018990752⟩, ⟨false, 46653450214834268⟩]⟩,
      some ⟨⟨207, 256⟩, ⟨1023, 1024⟩, [⟨false, 17358686041431215⟩, ⟨false, 16678515886018706⟩, ⟨false, 16031736557563560⟩, ⟨false, 15416533159566829⟩, ⟨false, 14831194956449195⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS04G0B0_ok :
    checkSupportSubcellSpec [5, 6, 7, 8, 9] ⟨9, 4⟩ ⟨5, 2⟩ ⟨49, 10⟩ ⟨39841163, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3765965165846313522⟩ ⟨2, 5⟩ ⟨1, 1⟩ supTailN5To9AS04G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN5To9AS04G0B0_bds supTailN5To9A_a0_eq supTailN5To9A_endN_eq supTailN5To9A_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5, 6, 7, 8, 9] ⟨9, 4⟩ ⟨5, 2⟩ ⟨49, 10⟩ supTailN5To9AS04G0B0.c ⟨⟨false, 3765965165846313522⟩, ⟨false, 3765965165846313522⟩⟩ ⟨⟨false, 12301031942208053440⟩, ⟨false, 12301031942208053440⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 464505069819181890⟩, ⟨false, 464505069819181890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9AS04G0B0.lowPanels)) (congrArg₂ List.append supTailN5To9AS04G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5, 6, 7, 8, 9] ⟨9, 4⟩ ⟨5, 2⟩ ⟨49, 10⟩ supTailN5To9AS04G0B0.c ⟨⟨false, 3765965165846313522⟩, ⟨false, 3765965165846313522⟩⟩ ⟨⟨false, 12301031942208053440⟩, ⟨false, 12301031942208053440⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 464505069819181890⟩, ⟨false, 464505069819181890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN5To9AS04G0B0.lowPanels)) (congrArg₂ List.append supTailN5To9AS04G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5, 6, 7, 8, 9] ⟨9, 4⟩ ⟨5, 2⟩ ⟨49, 10⟩ supTailN5To9AS04G0B0.c ⟨⟨false, 3765965165846313522⟩, ⟨false, 3765965165846313522⟩⟩ ⟨⟨false, 12301031942208053440⟩, ⟨false, 12301031942208053440⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 464505069819181890⟩, ⟨false, 464505069819181890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN5To9AS04G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5, 6, 7, 8, 9] ⟨9, 4⟩ ⟨5, 2⟩ ⟨49, 10⟩ supTailN5To9AS04G0B0.c ⟨⟨false, 3765965165846313522⟩, ⟨false, 3765965165846313522⟩⟩ ⟨⟨false, 12301031942208053440⟩, ⟨false, 12301031942208053440⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9AS04G0B0.highPanels)) (congrArg₂ List.append supTailN5To9AS04G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5, 6, 7, 8, 9] ⟨9, 4⟩ ⟨5, 2⟩ ⟨49, 10⟩ supTailN5To9AS04G0B0.c ⟨⟨false, 3765965165846313522⟩, ⟨false, 3765965165846313522⟩⟩ ⟨⟨false, 12301031942208053440⟩, ⟨false, 12301031942208053440⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN5To9AS04G0B0.highPanels)) (congrArg₂ List.append supTailN5To9AS04G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5, 6, 7, 8, 9] ⟨9, 4⟩ ⟨5, 2⟩ ⟨49, 10⟩ supTailN5To9AS04G0B0.c ⟨⟨false, 3765965165846313522⟩, ⟨false, 3765965165846313522⟩⟩ ⟨⟨false, 12301031942208053440⟩, ⟨false, 12301031942208053440⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN5To9AS04G0B0.highPanels))) = []))))))
    supTailN5To9AS04G0B0_fin

private theorem supTailN5To9AS04G0_ok :
    checkSupportHGroupSpec [5, 6, 7, 8, 9] ⟨9, 4⟩ ⟨5, 2⟩ ⟨49, 10⟩ ⟨39841163, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3765965165846313522⟩ supTailN5To9AS04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN5To9AS04G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN5To9AS04G0B0] at hsc
  cases hsc with
  | head => exact supTailN5To9AS04G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN5To9AStrip04_ok :
    checkSupportStripSpec [5, 6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9AStrip04 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN5To9AStrip04_head supTailN5To9AStrip04_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN5To9AS04G0] at hgrp
  cases hgrp with
  | head => exact supTailN5To9AS04G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN5To9AStrip05_dbase :
    computeStripDBaseHi supTailN5To9AStrip05.rhoLo supTailN5To9AStrip05.rhoHi supTailN5To9AStrip05.R
      supTailN5To9AStrip05.bRhoHiHi supTailN5To9AStrip05.bRhoLoHi supTailN5To9AStrip05.sRhoLo = some ⟨false, 4092871383935996104⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AStrip05_head :
    checkSupportStripHeader [5, 6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9AStrip05 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS05G0_head :
    checkSupportHGroupHeader ⟨11, 4⟩ supTailN5To9AS05G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS05G0B0_bds :
    computeSubcellBounds ⟨5, 2⟩ ⟨11, 4⟩ ⟨57, 10⟩ ⟨597466729, 1000000000⟩ ⟨false, 4092871383935996104⟩
      ⟨36363, 100000⟩ ⟨1, 1⟩ supTailN5To9AS05G0B0 =
      some (⟨⟨false, 4092871383935996104⟩, ⟨false, 4092871383935996104⟩⟩, ⟨⟨false, 15761087810760456935⟩, ⟨false, 15761087810760456935⟩⟩, ⟨⟨false, 230761514812122044⟩, ⟨false, 230761514812122044⟩⟩, ⟨⟨false, 515800264504145977⟩, ⟨false, 515800264504145977⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS05G0B0_low0 :
    evalSupportLowChunk16 [5, 6, 7, 8, 9] ⟨5, 2⟩ ⟨11, 4⟩ ⟨57, 10⟩ supTailN5To9AS05G0B0.c
      ⟨⟨false, 4092871383935996104⟩, ⟨false, 4092871383935996104⟩⟩ ⟨⟨false, 15761087810760456935⟩, ⟨false, 15761087810760456935⟩⟩ ⟨⟨false, 230761514812122044⟩, ⟨false, 230761514812122044⟩⟩ ⟨⟨false, 515800264504145977⟩, ⟨false, 515800264504145977⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9AS05G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2, 5⟩, [(⟨false, 63875166687959191⟩, ⟨false, 281294634708542351⟩), (⟨false, 69121877708474534⟩, ⟨false, 267957316947774556⟩), (⟨false, 72917068306975416⟩, ⟨false, 256020472306012701⟩), (⟨false, 75555270057660660⟩, ⟨false, 245299463086356087⟩), (⟨false, 77277342312411053⟩, ⟨false, 235630970001121185⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS05G0B0_high0 :
    evalSupportHighChunk16 [5, 6, 7, 8, 9] ⟨5, 2⟩ ⟨11, 4⟩ ⟨57, 10⟩ supTailN5To9AS05G0B0.c
      ⟨⟨false, 4092871383935996104⟩, ⟨false, 4092871383935996104⟩⟩ ⟨⟨false, 15761087810760456935⟩, ⟨false, 15761087810760456935⟩⟩ ⟨⟨false, 230761514812122044⟩, ⟨false, 230761514812122044⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9AS05G0B0.highPanels =
      [some ⟨⟨2, 5⟩, ⟨341, 384⟩, [⟨false, 111215940930367935⟩, ⟨false, 96789906126158432⟩, ⟨false, 84385995553374078⟩, ⟨false, 73710550856586332⟩, ⟨false, 64513462096660557⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS05G0B0_high1 :
    evalSupportHighChunk16 [5, 6, 7, 8, 9] ⟨5, 2⟩ ⟨11, 4⟩ ⟨57, 10⟩ supTailN5To9AS05G0B0.c
      ⟨⟨false, 4092871383935996104⟩, ⟨false, 4092871383935996104⟩⟩ ⟨⟨false, 15761087810760456935⟩, ⟨false, 15761087810760456935⟩⟩ ⟨⟨false, 230761514812122044⟩, ⟨false, 230761514812122044⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN5To9AS05G0B0.highPanels =
      [some ⟨⟨341, 384⟩, ⟨1023, 1024⟩, [⟨false, 6594706578208890⟩, ⟨false, 6471717527375584⟩, ⟨false, 6351373146459216⟩, ⟨false, 6233612361578932⟩, ⟨false, 6118375562790722⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS05G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5, 6, 7, 8, 9] ⟨5, 2⟩ ⟨11, 4⟩ ⟨57, 10⟩ ⟨597466729, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨36363, 100000⟩ ⟨1, 1⟩ supTailN5To9AS05G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨2, 5⟩, [(⟨false, 63875166687959191⟩, ⟨false, 281294634708542351⟩), (⟨false, 69121877708474534⟩, ⟨false, 267957316947774556⟩), (⟨false, 72917068306975416⟩, ⟨false, 256020472306012701⟩), (⟨false, 75555270057660660⟩, ⟨false, 245299463086356087⟩), (⟨false, 77277342312411053⟩, ⟨false, 235630970001121185⟩)]⟩]
      [some ⟨⟨2, 5⟩, ⟨341, 384⟩, [⟨false, 111215940930367935⟩, ⟨false, 96789906126158432⟩, ⟨false, 84385995553374078⟩, ⟨false, 73710550856586332⟩, ⟨false, 64513462096660557⟩]⟩,
      some ⟨⟨341, 384⟩, ⟨1023, 1024⟩, [⟨false, 6594706578208890⟩, ⟨false, 6471717527375584⟩, ⟨false, 6351373146459216⟩, ⟨false, 6233612361578932⟩, ⟨false, 6118375562790722⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS05G0B0_ok :
    checkSupportSubcellSpec [5, 6, 7, 8, 9] ⟨5, 2⟩ ⟨11, 4⟩ ⟨57, 10⟩ ⟨597466729, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4092871383935996104⟩ ⟨36363, 100000⟩ ⟨1, 1⟩ supTailN5To9AS05G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN5To9AS05G0B0_bds supTailN5To9A_a0_eq supTailN5To9A_endN_eq supTailN5To9A_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5, 6, 7, 8, 9] ⟨5, 2⟩ ⟨11, 4⟩ ⟨57, 10⟩ supTailN5To9AS05G0B0.c ⟨⟨false, 4092871383935996104⟩, ⟨false, 4092871383935996104⟩⟩ ⟨⟨false, 15761087810760456935⟩, ⟨false, 15761087810760456935⟩⟩ ⟨⟨false, 230761514812122044⟩, ⟨false, 230761514812122044⟩⟩ ⟨⟨false, 515800264504145977⟩, ⟨false, 515800264504145977⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9AS05G0B0.lowPanels)) (congrArg₂ List.append supTailN5To9AS05G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5, 6, 7, 8, 9] ⟨5, 2⟩ ⟨11, 4⟩ ⟨57, 10⟩ supTailN5To9AS05G0B0.c ⟨⟨false, 4092871383935996104⟩, ⟨false, 4092871383935996104⟩⟩ ⟨⟨false, 15761087810760456935⟩, ⟨false, 15761087810760456935⟩⟩ ⟨⟨false, 230761514812122044⟩, ⟨false, 230761514812122044⟩⟩ ⟨⟨false, 515800264504145977⟩, ⟨false, 515800264504145977⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN5To9AS05G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5, 6, 7, 8, 9] ⟨5, 2⟩ ⟨11, 4⟩ ⟨57, 10⟩ supTailN5To9AS05G0B0.c ⟨⟨false, 4092871383935996104⟩, ⟨false, 4092871383935996104⟩⟩ ⟨⟨false, 15761087810760456935⟩, ⟨false, 15761087810760456935⟩⟩ ⟨⟨false, 230761514812122044⟩, ⟨false, 230761514812122044⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9AS05G0B0.highPanels)) (congrArg₂ List.append supTailN5To9AS05G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5, 6, 7, 8, 9] ⟨5, 2⟩ ⟨11, 4⟩ ⟨57, 10⟩ supTailN5To9AS05G0B0.c ⟨⟨false, 4092871383935996104⟩, ⟨false, 4092871383935996104⟩⟩ ⟨⟨false, 15761087810760456935⟩, ⟨false, 15761087810760456935⟩⟩ ⟨⟨false, 230761514812122044⟩, ⟨false, 230761514812122044⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN5To9AS05G0B0.highPanels)) (congrArg₂ List.append supTailN5To9AS05G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5, 6, 7, 8, 9] ⟨5, 2⟩ ⟨11, 4⟩ ⟨57, 10⟩ supTailN5To9AS05G0B0.c ⟨⟨false, 4092871383935996104⟩, ⟨false, 4092871383935996104⟩⟩ ⟨⟨false, 15761087810760456935⟩, ⟨false, 15761087810760456935⟩⟩ ⟨⟨false, 230761514812122044⟩, ⟨false, 230761514812122044⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN5To9AS05G0B0.highPanels))) = []))))))
    supTailN5To9AS05G0B0_fin

private theorem supTailN5To9AS05G0_ok :
    checkSupportHGroupSpec [5, 6, 7, 8, 9] ⟨5, 2⟩ ⟨11, 4⟩ ⟨57, 10⟩ ⟨597466729, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4092871383935996104⟩ supTailN5To9AS05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN5To9AS05G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN5To9AS05G0B0] at hsc
  cases hsc with
  | head => exact supTailN5To9AS05G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN5To9AStrip05_ok :
    checkSupportStripSpec [5, 6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9AStrip05 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN5To9AStrip05_head supTailN5To9AStrip05_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN5To9AS05G0] at hgrp
  cases hgrp with
  | head => exact supTailN5To9AS05G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN5To9AStrip06_dbase :
    computeStripDBaseHi supTailN5To9AStrip06.rhoLo supTailN5To9AStrip06.rhoHi supTailN5To9AStrip06.R
      supTailN5To9AStrip06.bRhoHiHi supTailN5To9AStrip06.bRhoLoHi supTailN5To9AStrip06.sRhoLo = some ⟨false, 4303355447885744206⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AStrip06_head :
    checkSupportStripHeader [5, 6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9AStrip06 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS06G0_head :
    checkSupportHGroupHeader ⟨3, 1⟩ supTailN5To9AS06G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS06G0B0_bds :
    computeSubcellBounds ⟨11, 4⟩ ⟨3, 1⟩ ⟨57, 10⟩ ⟨140388203, 250000000⟩ ⟨false, 4303355447885744206⟩
      ⟨33333, 100000⟩ ⟨1, 1⟩ supTailN5To9AS06G0B0 =
      some (⟨⟨false, 4303355447885744206⟩, ⟨false, 4303355447885744206⟩⟩, ⟨⟨false, 17847968711639544072⟩, ⟨false, 17847968711639544072⟩⟩, ⟨⟨false, 278131374302070443⟩, ⟨false, 278131374302070443⟩⟩, ⟨⟨false, 566271703812501291⟩, ⟨false, 566271703812501291⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS06G0B0_low0 :
    evalSupportLowChunk16 [5, 6, 7, 8, 9] ⟨11, 4⟩ ⟨3, 1⟩ ⟨57, 10⟩ supTailN5To9AS06G0B0.c
      ⟨⟨false, 4303355447885744206⟩, ⟨false, 4303355447885744206⟩⟩ ⟨⟨false, 17847968711639544072⟩, ⟨false, 17847968711639544072⟩⟩ ⟨⟨false, 278131374302070443⟩, ⟨false, 278131374302070443⟩⟩ ⟨⟨false, 566271703812501291⟩, ⟨false, 566271703812501291⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9AS06G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨41, 100⟩, [(⟨false, 68889768088042952⟩, ⟨false, 292368681896432643⟩), (⟨false, 75430562676859255⟩, ⟨false, 279192289690860293⟩), (⟨false, 80507849204656709⟩, ⟨false, 267323746903243319⟩), (⟨false, 84394760003946003⟩, ⟨false, 256602975745347420⟩), (⟨false, 87319172922214071⟩, ⟨false, 246883638803747985⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS06G0B0_high0 :
    evalSupportHighChunk16 [5, 6, 7, 8, 9] ⟨11, 4⟩ ⟨3, 1⟩ ⟨57, 10⟩ supTailN5To9AS06G0B0.c
      ⟨⟨false, 4303355447885744206⟩, ⟨false, 4303355447885744206⟩⟩ ⟨⟨false, 17847968711639544072⟩, ⟨false, 17847968711639544072⟩⟩ ⟨⟨false, 278131374302070443⟩, ⟨false, 278131374302070443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9AS06G0B0.highPanels =
      [some ⟨⟨41, 100⟩, ⟨7867, 9216⟩, [⟨false, 110318250574661279⟩, ⟨false, 96884417675142914⟩, ⟨false, 85167548363823317⟩, ⟨false, 74942183163777448⟩, ⟨false, 66013328531121124⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS06G0B0_high1 :
    evalSupportHighChunk16 [5, 6, 7, 8, 9] ⟨11, 4⟩ ⟨3, 1⟩ ⟨57, 10⟩ supTailN5To9AS06G0B0.c
      ⟨⟨false, 4303355447885744206⟩, ⟨false, 4303355447885744206⟩⟩ ⟨⟨false, 17847968711639544072⟩, ⟨false, 17847968711639544072⟩⟩ ⟨⟨false, 278131374302070443⟩, ⟨false, 278131374302070443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN5To9AS06G0B0.highPanels =
      [some ⟨⟨7867, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10805591701433792⟩, ⟨false, 10512353364325781⟩, ⟨false, 10228338729068574⟩, ⟨false, 9953233805620729⟩, ⟨false, 9686735785364508⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9AS06G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5, 6, 7, 8, 9] ⟨11, 4⟩ ⟨3, 1⟩ ⟨57, 10⟩ ⟨140388203, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨33333, 100000⟩ ⟨1, 1⟩ supTailN5To9AS06G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨41, 100⟩, [(⟨false, 68889768088042952⟩, ⟨false, 292368681896432643⟩), (⟨false, 75430562676859255⟩, ⟨false, 279192289690860293⟩), (⟨false, 80507849204656709⟩, ⟨false, 267323746903243319⟩), (⟨false, 84394760003946003⟩, ⟨false, 256602975745347420⟩), (⟨false, 87319172922214071⟩, ⟨false, 246883638803747985⟩)]⟩]
      [some ⟨⟨41, 100⟩, ⟨7867, 9216⟩, [⟨false, 110318250574661279⟩, ⟨false, 96884417675142914⟩, ⟨false, 85167548363823317⟩, ⟨false, 74942183163777448⟩, ⟨false, 66013328531121124⟩]⟩,
      some ⟨⟨7867, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10805591701433792⟩, ⟨false, 10512353364325781⟩, ⟨false, 10228338729068574⟩, ⟨false, 9953233805620729⟩, ⟨false, 9686735785364508⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9AS06G0B0_ok :
    checkSupportSubcellSpec [5, 6, 7, 8, 9] ⟨11, 4⟩ ⟨3, 1⟩ ⟨57, 10⟩ ⟨140388203, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4303355447885744206⟩ ⟨33333, 100000⟩ ⟨1, 1⟩ supTailN5To9AS06G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN5To9AS06G0B0_bds supTailN5To9A_a0_eq supTailN5To9A_endN_eq supTailN5To9A_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5, 6, 7, 8, 9] ⟨11, 4⟩ ⟨3, 1⟩ ⟨57, 10⟩ supTailN5To9AS06G0B0.c ⟨⟨false, 4303355447885744206⟩, ⟨false, 4303355447885744206⟩⟩ ⟨⟨false, 17847968711639544072⟩, ⟨false, 17847968711639544072⟩⟩ ⟨⟨false, 278131374302070443⟩, ⟨false, 278131374302070443⟩⟩ ⟨⟨false, 566271703812501291⟩, ⟨false, 566271703812501291⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9AS06G0B0.lowPanels)) (congrArg₂ List.append supTailN5To9AS06G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5, 6, 7, 8, 9] ⟨11, 4⟩ ⟨3, 1⟩ ⟨57, 10⟩ supTailN5To9AS06G0B0.c ⟨⟨false, 4303355447885744206⟩, ⟨false, 4303355447885744206⟩⟩ ⟨⟨false, 17847968711639544072⟩, ⟨false, 17847968711639544072⟩⟩ ⟨⟨false, 278131374302070443⟩, ⟨false, 278131374302070443⟩⟩ ⟨⟨false, 566271703812501291⟩, ⟨false, 566271703812501291⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN5To9AS06G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5, 6, 7, 8, 9] ⟨11, 4⟩ ⟨3, 1⟩ ⟨57, 10⟩ supTailN5To9AS06G0B0.c ⟨⟨false, 4303355447885744206⟩, ⟨false, 4303355447885744206⟩⟩ ⟨⟨false, 17847968711639544072⟩, ⟨false, 17847968711639544072⟩⟩ ⟨⟨false, 278131374302070443⟩, ⟨false, 278131374302070443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9AS06G0B0.highPanels)) (congrArg₂ List.append supTailN5To9AS06G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5, 6, 7, 8, 9] ⟨11, 4⟩ ⟨3, 1⟩ ⟨57, 10⟩ supTailN5To9AS06G0B0.c ⟨⟨false, 4303355447885744206⟩, ⟨false, 4303355447885744206⟩⟩ ⟨⟨false, 17847968711639544072⟩, ⟨false, 17847968711639544072⟩⟩ ⟨⟨false, 278131374302070443⟩, ⟨false, 278131374302070443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN5To9AS06G0B0.highPanels)) (congrArg₂ List.append supTailN5To9AS06G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5, 6, 7, 8, 9] ⟨11, 4⟩ ⟨3, 1⟩ ⟨57, 10⟩ supTailN5To9AS06G0B0.c ⟨⟨false, 4303355447885744206⟩, ⟨false, 4303355447885744206⟩⟩ ⟨⟨false, 17847968711639544072⟩, ⟨false, 17847968711639544072⟩⟩ ⟨⟨false, 278131374302070443⟩, ⟨false, 278131374302070443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN5To9AS06G0B0.highPanels))) = []))))))
    supTailN5To9AS06G0B0_fin

private theorem supTailN5To9AS06G0_ok :
    checkSupportHGroupSpec [5, 6, 7, 8, 9] ⟨11, 4⟩ ⟨3, 1⟩ ⟨57, 10⟩ ⟨140388203, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4303355447885744206⟩ supTailN5To9AS06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN5To9AS06G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN5To9AS06G0B0] at hsc
  cases hsc with
  | head => exact supTailN5To9AS06G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN5To9AStrip06_ok :
    checkSupportStripSpec [5, 6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9AStrip06 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN5To9AStrip06_head supTailN5To9AStrip06_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN5To9AS06G0] at hgrp
  cases hgrp with
  | head => exact supTailN5To9AS06G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN5To9ACover_head :
    checkSupportCoverHeader supTailN5To9ACover = true := by
  prawitz_kernel_rfl

theorem supTailN5To9ACover_ok :
    checkSupportCoverSpec supTailN5To9ACover = true := by
  refine checkSupportCoverSpec_of_strips supTailN5To9ACover_head ?_
  intro strip hstrip
  change strip ∈ [supTailN5To9AStrip00, supTailN5To9AStrip01, supTailN5To9AStrip02, supTailN5To9AStrip03, supTailN5To9AStrip04, supTailN5To9AStrip05, supTailN5To9AStrip06] at hstrip
  cases hstrip with
  | head => exact supTailN5To9AStrip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact supTailN5To9AStrip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact supTailN5To9AStrip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact supTailN5To9AStrip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact supTailN5To9AStrip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact supTailN5To9AStrip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact supTailN5To9AStrip06_ok
              | tail _ hstrip =>
                nomatch hstrip

end BerryEsseen
