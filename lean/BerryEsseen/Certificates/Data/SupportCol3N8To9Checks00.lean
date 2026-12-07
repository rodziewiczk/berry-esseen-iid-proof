module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N8To9Data

/-!
# Bounded-Support Prawitz Cover `8 ≤ n ≤ 9` on `[237/200, 7361/4000]` — Kernel Verification (Slice 00)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N8To9Sl00_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Sl00_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Sl00_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip00_dbase :
    computeStripDBaseHi supCol3N8To9Strip00.rhoLo supCol3N8To9Strip00.rhoHi supCol3N8To9Strip00.R
      supCol3N8To9Strip00.bRhoHiHi supCol3N8To9Strip00.bRhoLoHi supCol3N8To9Strip00.sRhoLo = some ⟨false, 2456896948143326205⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip00_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip00 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S00G0_head :
    checkSupportHGroupHeader ⟨477, 400⟩ supCol3N8To9S00G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S00G0B0_bds :
    computeSubcellBounds ⟨237, 200⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨83857, 100000⟩ ⟨1, 1⟩ supCol3N8To9S00G0B0 =
      some (⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩, ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩, ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩, ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S00G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨237, 200⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N8To9S00G0B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1621, 10240⟩, [(⟨false, 8044561930651426⟩, ⟨false, 131081699828352111⟩), (⟨false, 8540690178569495⟩, ⟨false, 127604866677381185⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S00G0B0_low1 :
    evalSupportLowChunk16 [8, 9] ⟨237, 200⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N8To9S00G0B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S00G0B0.lowPanels =
      [some ⟨⟨1621, 10240⟩, ⟨8, 25⟩, [(⟨false, 14319574627653000⟩, ⟨false, 25833368142639836⟩), (⟨false, 12773021267088655⟩, ⟨false, 21425848736112587⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S00G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨237, 200⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N8To9S00G0B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S00G0B0.highPanels =
      [some ⟨⟨8, 25⟩, ⟨2017, 3200⟩, [⟨false, 1203997975120879⟩, ⟨false, 675557908207348⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S00G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨237, 200⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N8To9S00G0B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S00G0B0.highPanels =
      [some ⟨⟨2017, 3200⟩, ⟨1023, 1024⟩, [⟨false, 14970689032231599⟩, ⟨false, 13333252689687165⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨237, 200⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨83857, 100000⟩ ⟨1, 1⟩ supCol3N8To9S00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1621, 10240⟩, [(⟨false, 8044561930651426⟩, ⟨false, 131081699828352111⟩), (⟨false, 8540690178569495⟩, ⟨false, 127604866677381185⟩)]⟩,
      some ⟨⟨1621, 10240⟩, ⟨8, 25⟩, [(⟨false, 14319574627653000⟩, ⟨false, 25833368142639836⟩), (⟨false, 12773021267088655⟩, ⟨false, 21425848736112587⟩)]⟩]
      [some ⟨⟨8, 25⟩, ⟨2017, 3200⟩, [⟨false, 1203997975120879⟩, ⟨false, 675557908207348⟩]⟩,
      some ⟨⟨2017, 3200⟩, ⟨1023, 1024⟩, [⟨false, 14970689032231599⟩, ⟨false, 13333252689687165⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S00G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨237, 200⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨83857, 100000⟩ ⟨1, 1⟩ supCol3N8To9S00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S00G0B0_bds supCol3N8To9Sl00_a0_eq supCol3N8To9Sl00_endN_eq supCol3N8To9Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨237, 200⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N8To9S00G0B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S00G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S00G0B0_low0 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨237, 200⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N8To9S00G0B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S00G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S00G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨237, 200⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N8To9S00G0B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S00G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨237, 200⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N8To9S00G0B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S00G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨237, 200⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N8To9S00G0B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S00G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S00G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨237, 200⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N8To9S00G0B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S00G0B0.highPanels))) = []))))))
    supCol3N8To9S00G0B0_fin

private theorem supCol3N8To9S00G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨237, 200⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ supCol3N8To9S00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S00G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S00G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip00_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip00 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip00_head supCol3N8To9Strip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S00G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S00G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N8To9Strip01_dbase :
    computeStripDBaseHi supCol3N8To9Strip01.rhoLo supCol3N8To9Strip01.rhoHi supCol3N8To9Strip01.R
      supCol3N8To9Strip01.bRhoHiHi supCol3N8To9Strip01.bRhoLoHi supCol3N8To9Strip01.sRhoLo = some ⟨false, 2462904525803005801⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip01_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip01 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S01G0_head :
    checkSupportHGroupHeader ⟨6, 5⟩ supCol3N8To9S01G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S01G0B0_bds :
    computeSubcellBounds ⟨477, 400⟩ ⟨6, 5⟩ ⟨13, 5⟩ ⟨936229149, 1000000000⟩ ⟨false, 2462904525803005801⟩
      ⟨83333, 100000⟩ ⟨1, 1⟩ supCol3N8To9S01G0B0 =
      some (⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩, ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩, ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩, ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S01G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨477, 400⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N8To9S01G0B0.c
      ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S01G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨527, 2560⟩, [(⟨false, 13839468807045539⟩, ⟨false, 145953517576503067⟩), (⟨false, 14222356626749020⟩, ⟨false, 140558144785315456⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S01G0B0_low1 :
    evalSupportLowChunk16 [8, 9] ⟨477, 400⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N8To9S01G0B0.c
      ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S01G0B0.lowPanels =
      [some ⟨⟨527, 2560⟩, ⟨8, 25⟩, [(⟨false, 9173533876175081⟩, ⟨false, 10992189439719692⟩), (⟨false, 7775584839235082⟩, ⟨false, 8505574355013010⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S01G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨477, 400⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N8To9S01G0B0.c
      ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S01G0B0.highPanels =
      [some ⟨⟨8, 25⟩, ⟨327, 512⟩, [⟨false, 1315215099070037⟩, ⟨false, 749183331375566⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S01G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨477, 400⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N8To9S01G0B0.c
      ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S01G0B0.highPanels =
      [some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 15435978081676728⟩, ⟨false, 13792016086521222⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S01G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨477, 400⟩ ⟨6, 5⟩ ⟨13, 5⟩ ⟨936229149, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨83333, 100000⟩ ⟨1, 1⟩ supCol3N8To9S01G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨527, 2560⟩, [(⟨false, 13839468807045539⟩, ⟨false, 145953517576503067⟩), (⟨false, 14222356626749020⟩, ⟨false, 140558144785315456⟩)]⟩,
      some ⟨⟨527, 2560⟩, ⟨8, 25⟩, [(⟨false, 9173533876175081⟩, ⟨false, 10992189439719692⟩), (⟨false, 7775584839235082⟩, ⟨false, 8505574355013010⟩)]⟩]
      [some ⟨⟨8, 25⟩, ⟨327, 512⟩, [⟨false, 1315215099070037⟩, ⟨false, 749183331375566⟩]⟩,
      some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 15435978081676728⟩, ⟨false, 13792016086521222⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S01G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨477, 400⟩ ⟨6, 5⟩ ⟨13, 5⟩ ⟨936229149, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2462904525803005801⟩ ⟨83333, 100000⟩ ⟨1, 1⟩ supCol3N8To9S01G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S01G0B0_bds supCol3N8To9Sl00_a0_eq supCol3N8To9Sl00_endN_eq supCol3N8To9Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨477, 400⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N8To9S01G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S01G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S01G0B0_low0 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨477, 400⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N8To9S01G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S01G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S01G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨477, 400⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N8To9S01G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S01G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨477, 400⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N8To9S01G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S01G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S01G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨477, 400⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N8To9S01G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S01G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S01G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨477, 400⟩ ⟨6, 5⟩ ⟨13, 5⟩ supCol3N8To9S01G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2116912646523281615⟩, ⟨false, 2116912646523281615⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S01G0B0.highPanels))) = []))))))
    supCol3N8To9S01G0B0_fin

private theorem supCol3N8To9S01G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨477, 400⟩ ⟨6, 5⟩ ⟨13, 5⟩ ⟨936229149, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2462904525803005801⟩ supCol3N8To9S01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S01G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S01G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S01G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip01_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip01 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip01_head supCol3N8To9Strip01_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S01G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S01G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N8To9Strip02_dbase :
    computeStripDBaseHi supCol3N8To9Strip02.rhoLo supCol3N8To9Strip02.rhoHi supCol3N8To9Strip02.R
      supCol3N8To9Strip02.bRhoHiHi supCol3N8To9Strip02.bRhoLoHi supCol3N8To9Strip02.sRhoLo = some ⟨false, 2472937016998872157⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip02_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip02 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S02G0_head :
    checkSupportHGroupHeader ⟨97, 80⟩ supCol3N8To9S02G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S02G0B0_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ ⟨233107737, 250000000⟩ ⟨false, 2472937016998872157⟩
      ⟨41237, 50000⟩ ⟨1, 1⟩ supCol3N8To9S02G0B0 =
      some (⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩, ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩, ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩, ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S02G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N8To9S02G0B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S02G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1709, 12800⟩, [(⟨false, 5328299231541208⟩, ⟨false, 120157105804681228⟩), (⟨false, 5755180710103440⟩, ⟨false, 117792920816068293⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S02G0B0_low1 :
    evalSupportLowChunk16 [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N8To9S02G0B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S02G0B0.lowPanels =
      [some ⟨⟨1709, 12800⟩, ⟨3721, 12800⟩, [(⟨false, 16042930935667396⟩, ⟨false, 39075402631807463⟩), (⟨false, 15018671611940031⟩, ⟨false, 33842543963924866⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S02G0B0_low2 :
    evalSupportLowChunk16 [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N8To9S02G0B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N8To9S02G0B0.lowPanels =
      [some ⟨⟨3721, 12800⟩, ⟨33, 100⟩, [(⟨false, 2145790637723781⟩, ⟨false, 1484444634926922⟩), (⟨false, 1616225362596768⟩, ⟨false, 1010913530099561⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S02G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N8To9S02G0B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S02G0B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨839, 1400⟩, [⟨false, 1132909302273393⟩, ⟨false, 634225407753358⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S02G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N8To9S02G0B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S02G0B0.highPanels =
      [some ⟨⟨839, 1400⟩, ⟨13209, 16384⟩, [⟨false, 2743350066411994⟩, ⟨false, 1985101121084367⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S02G0B0_high2 :
    evalSupportHighChunk16 [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N8To9S02G0B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N8To9S02G0B0.highPanels =
      [some ⟨⟨13209, 16384⟩, ⟨1023, 1024⟩, [⟨false, 9904832142933383⟩, ⟨false, 9097078700132399⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S02G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨41237, 50000⟩ ⟨1, 1⟩ supCol3N8To9S02G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1709, 12800⟩, [(⟨false, 5328299231541208⟩, ⟨false, 120157105804681228⟩), (⟨false, 5755180710103440⟩, ⟨false, 117792920816068293⟩)]⟩,
      some ⟨⟨1709, 12800⟩, ⟨3721, 12800⟩, [(⟨false, 16042930935667396⟩, ⟨false, 39075402631807463⟩), (⟨false, 15018671611940031⟩, ⟨false, 33842543963924866⟩)]⟩,
      some ⟨⟨3721, 12800⟩, ⟨33, 100⟩, [(⟨false, 2145790637723781⟩, ⟨false, 1484444634926922⟩), (⟨false, 1616225362596768⟩, ⟨false, 1010913530099561⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨839, 1400⟩, [⟨false, 1132909302273393⟩, ⟨false, 634225407753358⟩]⟩,
      some ⟨⟨839, 1400⟩, ⟨13209, 16384⟩, [⟨false, 2743350066411994⟩, ⟨false, 1985101121084367⟩]⟩,
      some ⟨⟨13209, 16384⟩, ⟨1023, 1024⟩, [⟨false, 9904832142933383⟩, ⟨false, 9097078700132399⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S02G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ ⟨41237, 50000⟩ ⟨1, 1⟩ supCol3N8To9S02G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S02G0B0_bds supCol3N8To9Sl00_a0_eq supCol3N8To9Sl00_endN_eq supCol3N8To9Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N8To9S02G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S02G0B0_low0 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N8To9S02G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S02G0B0_low1 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N8To9S02G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N8To9S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S02G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N8To9S02G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N8To9S02G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N8To9S02G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S02G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S02G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N8To9S02G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S02G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S02G0B0_high1 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N8To9S02G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N8To9S02G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S02G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ supCol3N8To9S02G0B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2272902394796355473⟩, ⟨false, 2272902394796355473⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N8To9S02G0B0.highPanels))) = []))))))))
    supCol3N8To9S02G0B0_fin

private theorem supCol3N8To9S02G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨6, 5⟩ ⟨97, 80⟩ ⟨3, 1⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ supCol3N8To9S02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S02G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S02G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S02G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip02_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip02 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip02_head supCol3N8To9Strip02_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S02G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S02G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N8To9Strip03_dbase :
    computeStripDBaseHi supCol3N8To9Strip03.rhoLo supCol3N8To9Strip03.rhoHi supCol3N8To9Strip03.R
      supCol3N8To9Strip03.bRhoHiHi supCol3N8To9Strip03.bRhoLoHi supCol3N8To9Strip03.sRhoLo = some ⟨false, 2482994234902247816⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip03_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip03 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S03G0_head :
    checkSupportHGroupHeader ⟨49, 40⟩ supCol3N8To9S03G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S03G0B0_bds :
    computeSubcellBounds ⟨97, 80⟩ ⟨49, 40⟩ ⟨3, 1⟩ ⟨464327097, 500000000⟩ ⟨false, 2482994234902247816⟩
      ⟨2551, 3125⟩ ⟨1, 1⟩ supCol3N8To9S03G0B0 =
      some (⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩, ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩, ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩, ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S03G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨97, 80⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N8To9S03G0B0.c
      ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S03G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨543, 2560⟩, [(⟨false, 14793640051230049⟩, ⟨false, 149695150297771341⟩), (⟨false, 15196066435749943⟩, ⟨false, 144147646777300910⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S03G0B0_low1 :
    evalSupportLowChunk16 [8, 9] ⟨97, 80⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N8To9S03G0B0.c
      ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S03G0B0.lowPanels =
      [some ⟨⟨543, 2560⟩, ⟨33, 100⟩, [(⟨false, 9683488091243920⟩, ⟨false, 11062287526921255⟩), (⟨false, 8185460944655601⟩, ⟨false, 8543863972117187⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S03G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨97, 80⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N8To9S03G0B0.c
      ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S03G0B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨41, 64⟩, [⟨false, 1393077687554070⟩, ⟨false, 792601809020492⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S03G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨97, 80⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N8To9S03G0B0.c
      ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S03G0B0.highPanels =
      [some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 13455881660037821⟩, ⟨false, 11888844418777299⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S03G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨97, 80⟩ ⟨49, 40⟩ ⟨3, 1⟩ ⟨464327097, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2551, 3125⟩ ⟨1, 1⟩ supCol3N8To9S03G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨543, 2560⟩, [(⟨false, 14793640051230049⟩, ⟨false, 149695150297771341⟩), (⟨false, 15196066435749943⟩, ⟨false, 144147646777300910⟩)]⟩,
      some ⟨⟨543, 2560⟩, ⟨33, 100⟩, [(⟨false, 9683488091243920⟩, ⟨false, 11062287526921255⟩), (⟨false, 8185460944655601⟩, ⟨false, 8543863972117187⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨41, 64⟩, [⟨false, 1393077687554070⟩, ⟨false, 792601809020492⟩]⟩,
      some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 13455881660037821⟩, ⟨false, 11888844418777299⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S03G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨97, 80⟩ ⟨49, 40⟩ ⟨3, 1⟩ ⟨464327097, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2482994234902247816⟩ ⟨2551, 3125⟩ ⟨1, 1⟩ supCol3N8To9S03G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S03G0B0_bds supCol3N8To9Sl00_a0_eq supCol3N8To9Sl00_endN_eq supCol3N8To9Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨97, 80⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N8To9S03G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S03G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S03G0B0_low0 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨97, 80⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N8To9S03G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S03G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S03G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨97, 80⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N8To9S03G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 153509715810267924⟩, ⟨false, 153509715810267924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S03G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨97, 80⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N8To9S03G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S03G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S03G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨97, 80⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N8To9S03G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S03G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S03G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨97, 80⟩ ⟨49, 40⟩ ⟨3, 1⟩ supCol3N8To9S03G0B0.c ⟨⟨false, 2482994234902247816⟩, ⟨false, 2482994234902247816⟩⟩ ⟨⟨false, 2338783623631032442⟩, ⟨false, 2338783623631032442⟩⟩ ⟨⟨false, 20439581319272126⟩, ⟨false, 20439581319272126⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S03G0B0.highPanels))) = []))))))
    supCol3N8To9S03G0B0_fin

private theorem supCol3N8To9S03G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨97, 80⟩ ⟨49, 40⟩ ⟨3, 1⟩ ⟨464327097, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2482994234902247816⟩ supCol3N8To9S03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S03G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S03G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S03G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip03_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip03 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip03_head supCol3N8To9Strip03_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S03G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S03G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N8To9Strip04_dbase :
    computeStripDBaseHi supCol3N8To9Strip04.rhoLo supCol3N8To9Strip04.rhoHi supCol3N8To9Strip04.R
      supCol3N8To9Strip04.bRhoHiHi supCol3N8To9Strip04.bRhoLoHi supCol3N8To9Strip04.sRhoLo = some ⟨false, 2493076058456374795⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip04_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip04 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S04G0_head :
    checkSupportHGroupHeader ⟨99, 80⟩ supCol3N8To9S04G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S04G0B0_bds :
    computeSubcellBounds ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ ⟨462449391, 500000000⟩ ⟨false, 2493076058456374795⟩
      ⟨10101, 12500⟩ ⟨1, 1⟩ supCol3N8To9S04G0B0 =
      some (⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩, ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩, ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩, ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S04G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N8To9S04G0B0.c
      ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S04G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5757, 25600⟩, [(⟨false, 16748397322756186⟩, ⟨false, 152215189803180153⟩), (⟨false, 17052739395349898⟩, ⟨false, 146227011095027388⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S04G0B0_low1 :
    evalSupportLowChunk16 [8, 9] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N8To9S04G0B0.c
      ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S04G0B0.lowPanels =
      [some ⟨⟨5757, 25600⟩, ⟨8, 25⟩, [(⟨false, 8171168511694506⟩, ⟨false, 8285411203714856⟩), (⟨false, 6873284011068321⟩, ⟨false, 6302064611018912⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S04G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N8To9S04G0B0.c
      ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S04G0B0.highPanels =
      [some ⟨⟨8, 25⟩, ⟨83, 128⟩, [⟨false, 2247776410838855⟩, ⟨false, 1412045057570938⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S04G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N8To9S04G0B0.c
      ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S04G0B0.highPanels =
      [some ⟨⟨83, 128⟩, ⟨1023, 1024⟩, [⟨false, 14104241014048909⟩, ⟨false, 12506036970641232⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S04G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ ⟨462449391, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨10101, 12500⟩ ⟨1, 1⟩ supCol3N8To9S04G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5757, 25600⟩, [(⟨false, 16748397322756186⟩, ⟨false, 152215189803180153⟩), (⟨false, 17052739395349898⟩, ⟨false, 146227011095027388⟩)]⟩,
      some ⟨⟨5757, 25600⟩, ⟨8, 25⟩, [(⟨false, 8171168511694506⟩, ⟨false, 8285411203714856⟩), (⟨false, 6873284011068321⟩, ⟨false, 6302064611018912⟩)]⟩]
      [some ⟨⟨8, 25⟩, ⟨83, 128⟩, [⟨false, 2247776410838855⟩, ⟨false, 1412045057570938⟩]⟩,
      some ⟨⟨83, 128⟩, ⟨1023, 1024⟩, [⟨false, 14104241014048909⟩, ⟨false, 12506036970641232⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S04G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ ⟨462449391, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2493076058456374795⟩ ⟨10101, 12500⟩ ⟨1, 1⟩ supCol3N8To9S04G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S04G0B0_bds supCol3N8To9Sl00_a0_eq supCol3N8To9Sl00_endN_eq supCol3N8To9Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N8To9S04G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S04G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S04G0B0_low0 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N8To9S04G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S04G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S04G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N8To9S04G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S04G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N8To9S04G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S04G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S04G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N8To9S04G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S04G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S04G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ supCol3N8To9S04G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2404664852465709411⟩, ⟨false, 2404664852465709411⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S04G0B0.highPanels))) = []))))))
    supCol3N8To9S04G0B0_fin

private theorem supCol3N8To9S04G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨49, 40⟩ ⟨99, 80⟩ ⟨3, 1⟩ ⟨462449391, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2493076058456374795⟩ supCol3N8To9S04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S04G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S04G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S04G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip04_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip04 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip04_head supCol3N8To9Strip04_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S04G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S04G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N8To9Strip05_dbase :
    computeStripDBaseHi supCol3N8To9Strip05.rhoLo supCol3N8To9Strip05.rhoHi supCol3N8To9Strip05.R
      supCol3N8To9Strip05.bRhoHiHi supCol3N8To9Strip05.bRhoLoHi supCol3N8To9Strip05.sRhoLo = some ⟨false, 2503182368910338118⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip05_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip05 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S05G0_head :
    checkSupportHGroupHeader ⟨5, 4⟩ supCol3N8To9S05G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S05G0B0_bds :
    computeSubcellBounds ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ ⟨921164609, 1000000000⟩ ⟨false, 2503182368910338118⟩
      ⟨4, 5⟩ ⟨1, 1⟩ supCol3N8To9S05G0B0 =
      some (⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩, ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩, ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩, ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S05G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N8To9S05G0B0.c
      ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S05G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5933, 25600⟩, [(⟨false, 17782207079218409⟩, ⟨false, 154297894927726597⟩), (⟨false, 18049801983266077⟩, ⟨false, 148106931409701526⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S05G0B0_low1 :
    evalSupportLowChunk16 [8, 9] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N8To9S05G0B0.c
      ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S05G0B0.lowPanels =
      [some ⟨⟨5933, 25600⟩, ⟨33, 100⟩, [(⟨false, 8657229848115520⟩, ⟨false, 7763954957739400⟩), (⟨false, 7255453640248000⟩, ⟨false, 5857889970128628⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S05G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N8To9S05G0B0.c
      ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S05G0B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨335, 512⟩, [⟨false, 1964266380405354⟩, ⟨false, 1191237137717230⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S05G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N8To9S05G0B0.c
      ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S05G0B0.highPanels =
      [some ⟨⟨335, 512⟩, ⟨1023, 1024⟩, [⟨false, 13619795894591557⟩, ⟨false, 12040050395168148⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S05G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ ⟨921164609, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨4, 5⟩ ⟨1, 1⟩ supCol3N8To9S05G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5933, 25600⟩, [(⟨false, 17782207079218409⟩, ⟨false, 154297894927726597⟩), (⟨false, 18049801983266077⟩, ⟨false, 148106931409701526⟩)]⟩,
      some ⟨⟨5933, 25600⟩, ⟨33, 100⟩, [(⟨false, 8657229848115520⟩, ⟨false, 7763954957739400⟩), (⟨false, 7255453640248000⟩, ⟨false, 5857889970128628⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨335, 512⟩, [⟨false, 1964266380405354⟩, ⟨false, 1191237137717230⟩]⟩,
      some ⟨⟨335, 512⟩, ⟨1023, 1024⟩, [⟨false, 13619795894591557⟩, ⟨false, 12040050395168148⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S05G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ ⟨921164609, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2503182368910338118⟩ ⟨4, 5⟩ ⟨1, 1⟩ supCol3N8To9S05G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S05G0B0_bds supCol3N8To9Sl00_a0_eq supCol3N8To9Sl00_endN_eq supCol3N8To9Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N8To9S05G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S05G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S05G0B0_low0 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N8To9S05G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S05G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S05G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N8To9S05G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S05G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N8To9S05G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S05G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S05G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N8To9S05G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S05G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S05G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ supCol3N8To9S05G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2470546081300386380⟩, ⟨false, 2470546081300386380⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S05G0B0.highPanels))) = []))))))
    supCol3N8To9S05G0B0_fin

private theorem supCol3N8To9S05G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨99, 80⟩ ⟨5, 4⟩ ⟨3, 1⟩ ⟨921164609, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2503182368910338118⟩ supCol3N8To9S05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S05G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S05G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S05G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip05_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip05 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip05_head supCol3N8To9Strip05_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S05G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S05G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N8To9Strip06_dbase :
    computeStripDBaseHi supCol3N8To9Strip06.rhoLo supCol3N8To9Strip06.rhoHi supCol3N8To9Strip06.R
      supCol3N8To9Strip06.bRhoHiHi supCol3N8To9Strip06.bRhoLoHi supCol3N8To9Strip06.sRhoLo = some ⟨false, 2523467975514113903⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip06_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip06 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S06G0_head :
    checkSupportHGroupHeader ⟨51, 40⟩ supCol3N8To9S06G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S06G0B0_bds :
    computeSubcellBounds ⟨5, 4⟩ ⟨51, 40⟩ ⟨3, 1⟩ ⟨57109973, 62500000⟩ ⟨false, 2523467975514113903⟩
      ⟨78431, 100000⟩ ⟨1, 1⟩ supCol3N8To9S06G0B0 =
      some (⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩, ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩, ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩, ⟨⟨false, 170862082266667403⟩, ⟨false, 170862082266667403⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S06G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨5, 4⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N8To9S06G0B0.c
      ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 170862082266667403⟩, ⟨false, 170862082266667403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S06G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5757, 25600⟩, [(⟨false, 17794126123388606⟩, ⟨false, 153098566307332091⟩), (⟨false, 18144848053977267⟩, ⟨false, 147131200289636507⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S06G0B0_low1 :
    evalSupportLowChunk16 [8, 9] ⟨5, 4⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N8To9S06G0B0.c
      ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 170862082266667403⟩, ⟨false, 170862082266667403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S06G0B0.lowPanels =
      [some ⟨⟨5757, 25600⟩, ⟨8, 25⟩, [(⟨false, 8949148430709536⟩, ⟨false, 8610439542721601⟩), (⟨false, 7577865850450825⟩, ⟨false, 6577752265529089⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S06G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨5, 4⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N8To9S06G0B0.c
      ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S06G0B0.highPanels =
      [some ⟨⟨8, 25⟩, ⟨5671, 8192⟩, [⟨false, 2729800909447452⟩, ⟨false, 1664118672717728⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S06G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨5, 4⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N8To9S06G0B0.c
      ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S06G0B0.highPanels =
      [some ⟨⟨5671, 8192⟩, ⟨1023, 1024⟩, [⟨false, 14658505238695067⟩, ⟨false, 13114501805648283⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S06G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨5, 4⟩ ⟨51, 40⟩ ⟨3, 1⟩ ⟨57109973, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨78431, 100000⟩ ⟨1, 1⟩ supCol3N8To9S06G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5757, 25600⟩, [(⟨false, 17794126123388606⟩, ⟨false, 153098566307332091⟩), (⟨false, 18144848053977267⟩, ⟨false, 147131200289636507⟩)]⟩,
      some ⟨⟨5757, 25600⟩, ⟨8, 25⟩, [(⟨false, 8949148430709536⟩, ⟨false, 8610439542721601⟩), (⟨false, 7577865850450825⟩, ⟨false, 6577752265529089⟩)]⟩]
      [some ⟨⟨8, 25⟩, ⟨5671, 8192⟩, [⟨false, 2729800909447452⟩, ⟨false, 1664118672717728⟩]⟩,
      some ⟨⟨5671, 8192⟩, ⟨1023, 1024⟩, [⟨false, 14658505238695067⟩, ⟨false, 13114501805648283⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S06G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨5, 4⟩ ⟨51, 40⟩ ⟨3, 1⟩ ⟨57109973, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2523467975514113903⟩ ⟨78431, 100000⟩ ⟨1, 1⟩ supCol3N8To9S06G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S06G0B0_bds supCol3N8To9Sl00_a0_eq supCol3N8To9Sl00_endN_eq supCol3N8To9Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨5, 4⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N8To9S06G0B0.c ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 170862082266667403⟩, ⟨false, 170862082266667403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S06G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S06G0B0_low0 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨5, 4⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N8To9S06G0B0.c ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 170862082266667403⟩, ⟨false, 170862082266667403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S06G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S06G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨5, 4⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N8To9S06G0B0.c ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 170862082266667403⟩, ⟨false, 170862082266667403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S06G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨5, 4⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N8To9S06G0B0.c ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S06G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S06G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨5, 4⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N8To9S06G0B0.c ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S06G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S06G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨5, 4⟩ ⟨51, 40⟩ ⟨3, 1⟩ supCol3N8To9S06G0B0.c ⟨⟨false, 2523467975514113903⟩, ⟨false, 2523467975514113903⟩⟩ ⟨⟨false, 2602308538969740324⟩, ⟨false, 2602308538969740324⟩⟩ ⟨⟨false, 25321629477677836⟩, ⟨false, 25321629477677836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S06G0B0.highPanels))) = []))))))
    supCol3N8To9S06G0B0_fin

private theorem supCol3N8To9S06G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨5, 4⟩ ⟨51, 40⟩ ⟨3, 1⟩ ⟨57109973, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2523467975514113903⟩ supCol3N8To9S06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S06G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S06G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S06G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip06_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip06 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip06_head supCol3N8To9Strip06_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S06G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S06G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N8To9Strip07_dbase :
    computeStripDBaseHi supCol3N8To9Strip07.rhoLo supCol3N8To9Strip07.rhoHi supCol3N8To9Strip07.R
      supCol3N8To9Strip07.bRhoHiHi supCol3N8To9Strip07.bRhoLoHi supCol3N8To9Strip07.sRhoLo = some ⟨false, 2543850097788726344⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip07_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip07 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S07G0_head :
    checkSupportHGroupHeader ⟨13, 10⟩ supCol3N8To9S07G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S07G0B0_bds :
    computeSubcellBounds ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ ⟨906438241, 1000000000⟩ ⟨false, 2543850097788726344⟩
      ⟨76923, 100000⟩ ⟨1, 1⟩ supCol3N8To9S07G0B0 =
      some (⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩, ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩, ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩, ⟨⟨false, 179060925091451601⟩, ⟨false, 179060925091451601⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S07G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N8To9S07G0B0.c
      ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 179060925091451601⟩, ⟨false, 179060925091451601⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S07G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1561, 6400⟩, [(⟨false, 21224862928159071⟩, ⟨false, 156123188402807253⟩), (⟨false, 21405767167161403⟩, ⟨false, 149567462764214831⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S07G0B0_low1 :
    evalSupportLowChunk16 [8, 9] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N8To9S07G0B0.c
      ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 179060925091451601⟩, ⟨false, 179060925091451601⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S07G0B0.lowPanels =
      [some ⟨⟨1561, 6400⟩, ⟨8, 25⟩, [(⟨false, 7499422723138201⟩, ⟨false, 5657724654239325⟩), (⟨false, 6265414707956380⟩, ⟨false, 4216575822838133⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S07G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N8To9S07G0B0.c
      ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S07G0B0.highPanels =
      [some ⟨⟨8, 25⟩, ⟨3015, 4096⟩, [⟨false, 4404199423917437⟩, ⟨false, 2855543952774282⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S07G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N8To9S07G0B0.c
      ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S07G0B0.highPanels =
      [some ⟨⟨3015, 4096⟩, ⟨1023, 1024⟩, [⟨false, 15096057226570209⟩, ⟨false, 13752774382132608⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S07G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ ⟨906438241, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨76923, 100000⟩ ⟨1, 1⟩ supCol3N8To9S07G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1561, 6400⟩, [(⟨false, 21224862928159071⟩, ⟨false, 156123188402807253⟩), (⟨false, 21405767167161403⟩, ⟨false, 149567462764214831⟩)]⟩,
      some ⟨⟨1561, 6400⟩, ⟨8, 25⟩, [(⟨false, 7499422723138201⟩, ⟨false, 5657724654239325⟩), (⟨false, 6265414707956380⟩, ⟨false, 4216575822838133⟩)]⟩]
      [some ⟨⟨8, 25⟩, ⟨3015, 4096⟩, [⟨false, 4404199423917437⟩, ⟨false, 2855543952774282⟩]⟩,
      some ⟨⟨3015, 4096⟩, ⟨1023, 1024⟩, [⟨false, 15096057226570209⟩, ⟨false, 13752774382132608⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S07G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ ⟨906438241, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2543850097788726344⟩ ⟨76923, 100000⟩ ⟨1, 1⟩ supCol3N8To9S07G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S07G0B0_bds supCol3N8To9Sl00_a0_eq supCol3N8To9Sl00_endN_eq supCol3N8To9Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N8To9S07G0B0.c ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 179060925091451601⟩, ⟨false, 179060925091451601⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S07G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S07G0B0_low0 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N8To9S07G0B0.c ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 179060925091451601⟩, ⟨false, 179060925091451601⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S07G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S07G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N8To9S07G0B0.c ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 179060925091451601⟩, ⟨false, 179060925091451601⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S07G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N8To9S07G0B0.c ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S07G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S07G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N8To9S07G0B0.c ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S07G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S07G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ supCol3N8To9S07G0B0.c ⟨⟨false, 2543850097788726344⟩, ⟨false, 2543850097788726344⟩⟩ ⟨⟨false, 2734070996639094262⟩, ⟨false, 2734070996639094262⟩⟩ ⟨⟨false, 27810058851786315⟩, ⟨false, 27810058851786315⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S07G0B0.highPanels))) = []))))))
    supCol3N8To9S07G0B0_fin

private theorem supCol3N8To9S07G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨51, 40⟩ ⟨13, 10⟩ ⟨3, 1⟩ ⟨906438241, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2543850097788726344⟩ supCol3N8To9S07G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S07G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S07G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S07G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip07_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip07 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip07_head supCol3N8To9Strip07_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S07G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S07G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
