module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N10To14Data

/-!
# Bounded-Support Prawitz Cover `10 ≤ n ≤ 14` on `[23/20, 71/50]` (`R = 3`) — Kernel Verification (Slice 01)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N10To14Sl01_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Sl01_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Sl01_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Strip02_dbase :
    computeStripDBaseHi supCol3N10To14Strip02.rhoLo supCol3N10To14Strip02.rhoHi supCol3N10To14Strip02.R
      supCol3N10To14Strip02.bRhoHiHi supCol3N10To14Strip02.bRhoLoHi supCol3N10To14Strip02.sRhoLo = some ⟨false, 2428049304877403711⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Strip02_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip02 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S02G0_head :
    checkSupportHGroupHeader ⟨14801, 12800⟩ supCol3N10To14S02G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S02G0B0_bds :
    computeSubcellBounds ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ ⟨949668939, 1000000000⟩ ⟨false, 2428049304877403711⟩
      ⟨1081, 1250⟩ ⟨1, 1⟩ supCol3N10To14S02G0B0 =
      some (⟨⟨false, 2428049304877403711⟩, ⟨false, 2428049304877403711⟩⟩, ⟨⟨false, 1976848622720525835⟩, ⟨false, 1976848622720525835⟩⟩, ⟨⟨false, 13938297018765786⟩, ⟨false, 13938297018765786⟩⟩, ⟨⟨false, 126766566453984939⟩, ⟨false, 126766566453984939⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S02G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ supCol3N10To14S02G0B0.c
      ⟨⟨false, 2428049304877403711⟩, ⟨false, 2428049304877403711⟩⟩ ⟨⟨false, 1976848622720525835⟩, ⟨false, 1976848622720525835⟩⟩ ⟨⟨false, 13938297018765786⟩, ⟨false, 13938297018765786⟩⟩ ⟨⟨false, 126766566453984939⟩, ⟨false, 126766566453984939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S02G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1161, 10240⟩, [(⟨false, 3935541935737959⟩, ⟨false, 103087333978102569⟩), (⟨false, 4192763213337498⟩, ⟨false, 101471003229790270⟩), (⟨false, 4430982137109645⟩, ⟨false, 99904487790787835⟩), (⟨false, 4651376666483705⟩, ⟨false, 98385902975631715⟩), (⟨false, 4855059145891330⟩, ⟨false, 96913371738427982⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S02G0B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ supCol3N10To14S02G0B0.c
      ⟨⟨false, 2428049304877403711⟩, ⟨false, 2428049304877403711⟩⟩ ⟨⟨false, 1976848622720525835⟩, ⟨false, 1976848622720525835⟩⟩ ⟨⟨false, 13938297018765786⟩, ⟨false, 13938297018765786⟩⟩ ⟨⟨false, 126766566453984939⟩, ⟨false, 126766566453984939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S02G0B0.lowPanels =
      [some ⟨⟨1161, 10240⟩, ⟨2617, 10240⟩, [(⟨false, 12393002797673937⟩, ⟨false, 35334565242599184⟩), (⟨false, 11732757027609578⟩, ⟨false, 31460643062922878⟩), (⟨false, 11063641034429893⟩, ⟨false, 28088385957496765⟩), (⟨false, 10404238328661658⟩, ⟨false, 25142298777993579⟩), (⟨false, 9765453242200240⟩, ⟨false, 22559671393968165⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S02G0B0_low2 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ supCol3N10To14S02G0B0.c
      ⟨⟨false, 2428049304877403711⟩, ⟨false, 2428049304877403711⟩⟩ ⟨⟨false, 1976848622720525835⟩, ⟨false, 1976848622720525835⟩⟩ ⟨⟨false, 13938297018765786⟩, ⟨false, 13938297018765786⟩⟩ ⟨⟨false, 126766566453984939⟩, ⟨false, 126766566453984939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N10To14S02G0B0.lowPanels =
      [some ⟨⟨2617, 10240⟩, ⟨3, 10⟩, [(⟨false, 1746451358268776⟩, ⟨false, 1334974451335248⟩), (⟨false, 1356871501305789⟩, ⟨false, 958673562796142⟩), (⟨false, 1047735592311024⟩, ⟨false, 689131209789822⟩), (⟨false, 804442872375655⟩, ⟨false, 495864344485911⟩), (⟨false, 614678720078264⟩, ⟨false, 357149114456288⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S02G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ supCol3N10To14S02G0B0.c
      ⟨⟨false, 2428049304877403711⟩, ⟨false, 2428049304877403711⟩⟩ ⟨⟨false, 1976848622720525835⟩, ⟨false, 1976848622720525835⟩⟩ ⟨⟨false, 13938297018765786⟩, ⟨false, 13938297018765786⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S02G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨157, 256⟩, [⟨false, 505100400904569⟩, ⟨false, 302799569731958⟩, ⟨false, 183468684506264⟩, ⟨false, 112212067176323⟩, ⟨false, 69208066574981⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S02G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ supCol3N10To14S02G0B0.c
      ⟨⟨false, 2428049304877403711⟩, ⟨false, 2428049304877403711⟩⟩ ⟨⟨false, 1976848622720525835⟩, ⟨false, 1976848622720525835⟩⟩ ⟨⟨false, 13938297018765786⟩, ⟨false, 13938297018765786⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S02G0B0.highPanels =
      [some ⟨⟨157, 256⟩, ⟨14533, 16384⟩, [⟨false, 6656218706385521⟩, ⟨false, 5718214154521419⟩, ⟨false, 4951214646334627⟩, ⟨false, 4315761672326334⟩, ⟨false, 3783559001138814⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S02G0B0_high2 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ supCol3N10To14S02G0B0.c
      ⟨⟨false, 2428049304877403711⟩, ⟨false, 2428049304877403711⟩⟩ ⟨⟨false, 1976848622720525835⟩, ⟨false, 1976848622720525835⟩⟩ ⟨⟨false, 13938297018765786⟩, ⟨false, 13938297018765786⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N10To14S02G0B0.highPanels =
      [some ⟨⟨14533, 16384⟩, ⟨1023, 1024⟩, [⟨false, 5550785973761278⟩, ⟨false, 5402893844259352⟩, ⟨false, 5260386793189073⟩, ⟨false, 5123043042614492⟩, ⟨false, 4991136386506308⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S02G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ ⟨949668939, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨1081, 1250⟩ ⟨1, 1⟩ supCol3N10To14S02G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1161, 10240⟩, [(⟨false, 3935541935737959⟩, ⟨false, 103087333978102569⟩), (⟨false, 4192763213337498⟩, ⟨false, 101471003229790270⟩), (⟨false, 4430982137109645⟩, ⟨false, 99904487790787835⟩), (⟨false, 4651376666483705⟩, ⟨false, 98385902975631715⟩), (⟨false, 4855059145891330⟩, ⟨false, 96913371738427982⟩)]⟩,
      some ⟨⟨1161, 10240⟩, ⟨2617, 10240⟩, [(⟨false, 12393002797673937⟩, ⟨false, 35334565242599184⟩), (⟨false, 11732757027609578⟩, ⟨false, 31460643062922878⟩), (⟨false, 11063641034429893⟩, ⟨false, 28088385957496765⟩), (⟨false, 10404238328661658⟩, ⟨false, 25142298777993579⟩), (⟨false, 9765453242200240⟩, ⟨false, 22559671393968165⟩)]⟩,
      some ⟨⟨2617, 10240⟩, ⟨3, 10⟩, [(⟨false, 1746451358268776⟩, ⟨false, 1334974451335248⟩), (⟨false, 1356871501305789⟩, ⟨false, 958673562796142⟩), (⟨false, 1047735592311024⟩, ⟨false, 689131209789822⟩), (⟨false, 804442872375655⟩, ⟨false, 495864344485911⟩), (⟨false, 614678720078264⟩, ⟨false, 357149114456288⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨157, 256⟩, [⟨false, 505100400904569⟩, ⟨false, 302799569731958⟩, ⟨false, 183468684506264⟩, ⟨false, 112212067176323⟩, ⟨false, 69208066574981⟩]⟩,
      some ⟨⟨157, 256⟩, ⟨14533, 16384⟩, [⟨false, 6656218706385521⟩, ⟨false, 5718214154521419⟩, ⟨false, 4951214646334627⟩, ⟨false, 4315761672326334⟩, ⟨false, 3783559001138814⟩]⟩,
      some ⟨⟨14533, 16384⟩, ⟨1023, 1024⟩, [⟨false, 5550785973761278⟩, ⟨false, 5402893844259352⟩, ⟨false, 5260386793189073⟩, ⟨false, 5123043042614492⟩, ⟨false, 4991136386506308⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S02G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ ⟨949668939, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2428049304877403711⟩ ⟨1081, 1250⟩ ⟨1, 1⟩ supCol3N10To14S02G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N10To14S02G0B0_bds supCol3N10To14Sl01_a0_eq supCol3N10To14Sl01_endN_eq supCol3N10To14Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ supCol3N10To14S02G0B0.c ⟨⟨false, 2428049304877403711⟩, ⟨false, 2428049304877403711⟩⟩ ⟨⟨false, 1976848622720525835⟩, ⟨false, 1976848622720525835⟩⟩ ⟨⟨false, 13938297018765786⟩, ⟨false, 13938297018765786⟩⟩ ⟨⟨false, 126766566453984939⟩, ⟨false, 126766566453984939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S02G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ supCol3N10To14S02G0B0.c ⟨⟨false, 2428049304877403711⟩, ⟨false, 2428049304877403711⟩⟩ ⟨⟨false, 1976848622720525835⟩, ⟨false, 1976848622720525835⟩⟩ ⟨⟨false, 13938297018765786⟩, ⟨false, 13938297018765786⟩⟩ ⟨⟨false, 126766566453984939⟩, ⟨false, 126766566453984939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S02G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ supCol3N10To14S02G0B0.c ⟨⟨false, 2428049304877403711⟩, ⟨false, 2428049304877403711⟩⟩ ⟨⟨false, 1976848622720525835⟩, ⟨false, 1976848622720525835⟩⟩ ⟨⟨false, 13938297018765786⟩, ⟨false, 13938297018765786⟩⟩ ⟨⟨false, 126766566453984939⟩, ⟨false, 126766566453984939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N10To14S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S02G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ supCol3N10To14S02G0B0.c ⟨⟨false, 2428049304877403711⟩, ⟨false, 2428049304877403711⟩⟩ ⟨⟨false, 1976848622720525835⟩, ⟨false, 1976848622720525835⟩⟩ ⟨⟨false, 13938297018765786⟩, ⟨false, 13938297018765786⟩⟩ ⟨⟨false, 126766566453984939⟩, ⟨false, 126766566453984939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N10To14S02G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ supCol3N10To14S02G0B0.c ⟨⟨false, 2428049304877403711⟩, ⟨false, 2428049304877403711⟩⟩ ⟨⟨false, 1976848622720525835⟩, ⟨false, 1976848622720525835⟩⟩ ⟨⟨false, 13938297018765786⟩, ⟨false, 13938297018765786⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S02G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S02G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ supCol3N10To14S02G0B0.c ⟨⟨false, 2428049304877403711⟩, ⟨false, 2428049304877403711⟩⟩ ⟨⟨false, 1976848622720525835⟩, ⟨false, 1976848622720525835⟩⟩ ⟨⟨false, 13938297018765786⟩, ⟨false, 13938297018765786⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S02G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S02G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ supCol3N10To14S02G0B0.c ⟨⟨false, 2428049304877403711⟩, ⟨false, 2428049304877403711⟩⟩ ⟨⟨false, 1976848622720525835⟩, ⟨false, 1976848622720525835⟩⟩ ⟨⟨false, 13938297018765786⟩, ⟨false, 13938297018765786⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N10To14S02G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S02G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ supCol3N10To14S02G0B0.c ⟨⟨false, 2428049304877403711⟩, ⟨false, 2428049304877403711⟩⟩ ⟨⟨false, 1976848622720525835⟩, ⟨false, 1976848622720525835⟩⟩ ⟨⟨false, 13938297018765786⟩, ⟨false, 13938297018765786⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N10To14S02G0B0.highPanels))) = []))))))))
    supCol3N10To14S02G0B0_fin

private theorem supCol3N10To14S02G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨7387, 6400⟩ ⟨14801, 12800⟩ ⟨3, 1⟩ ⟨949668939, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2428049304877403711⟩ supCol3N10To14S02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N10To14S02G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N10To14S02G0B0] at hsc
  cases hsc with
  | head => exact supCol3N10To14S02G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N10To14Strip02_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip02 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N10To14Strip02_head supCol3N10To14Strip02_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N10To14S02G0] at hgrp
  cases hgrp with
  | head => exact supCol3N10To14S02G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N10To14Strip03_dbase :
    computeStripDBaseHi supCol3N10To14Strip03.rhoLo supCol3N10To14Strip03.rhoHi supCol3N10To14Strip03.R
      supCol3N10To14Strip03.bRhoHiHi supCol3N10To14Strip03.bRhoLoHi supCol3N10To14Strip03.sRhoLo = some ⟨false, 2429725786483996601⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Strip03_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip03 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S03G0_head :
    checkSupportHGroupHeader ⟨3707, 3200⟩ supCol3N10To14S03G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S03G0B0_bds :
    computeSubcellBounds ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ ⟨11862671, 12500000⟩ ⟨false, 2429725786483996601⟩
      ⟨86323, 100000⟩ ⟨1, 1⟩ supCol3N10To14S03G0B0 =
      some (⟨⟨false, 2429725786483996601⟩, ⟨false, 2429725786483996601⟩⟩, ⟨⟨false, 1987966080086377575⟩, ⟨false, 1987966080086377575⟩⟩, ⟨⟨false, 14134512653237048⟩, ⟨false, 14134512653237048⟩⟩, ⟨⟨false, 127655722923238245⟩, ⟨false, 127655722923238245⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S03G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ supCol3N10To14S03G0B0.c
      ⟨⟨false, 2429725786483996601⟩, ⟨false, 2429725786483996601⟩⟩ ⟨⟨false, 1987966080086377575⟩, ⟨false, 1987966080086377575⟩⟩ ⟨⟨false, 14134512653237048⟩, ⟨false, 14134512653237048⟩⟩ ⟨⟨false, 127655722923238245⟩, ⟨false, 127655722923238245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S03G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨313, 2560⟩, [(⟨false, 4758106894275834⟩, ⟨false, 108017363398824570⟩), (⟨false, 5044872098641211⟩, ⟨false, 106107814224932030⟩), (⟨false, 5306506842439441⟩, ⟨false, 104265580326244512⟩), (⟨false, 5544826124451053⟩, ⟨false, 102487731159994704⟩), (⟨false, 5761525459510901⟩, ⟨false, 100771406410850956⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S03G0B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ supCol3N10To14S03G0B0.c
      ⟨⟨false, 2429725786483996601⟩, ⟨false, 2429725786483996601⟩⟩ ⟨⟨false, 1987966080086377575⟩, ⟨false, 1987966080086377575⟩⟩ ⟨⟨false, 14134512653237048⟩, ⟨false, 14134512653237048⟩⟩ ⟨⟨false, 127655722923238245⟩, ⟨false, 127655722923238245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S03G0B0.lowPanels =
      [some ⟨⟨313, 2560⟩, ⟨1065, 4096⟩, [(⟨false, 11902918984967625⟩, ⟨false, 30614752287336949⟩), (⟨false, 11169743697597582⟩, ⟨false, 26981006910354081⟩), (⟨false, 10441542749930557⟩, ⟨false, 23844973659885008⟩), (⟨false, 9734459092517950⟩, ⟨false, 21128751904034538⟩), (⟨false, 9058198594676988⟩, ⟨false, 18768042767140682⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S03G0B0_low2 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ supCol3N10To14S03G0B0.c
      ⟨⟨false, 2429725786483996601⟩, ⟨false, 2429725786483996601⟩⟩ ⟨⟨false, 1987966080086377575⟩, ⟨false, 1987966080086377575⟩⟩ ⟨⟨false, 14134512653237048⟩, ⟨false, 14134512653237048⟩⟩ ⟨⟨false, 127655722923238245⟩, ⟨false, 127655722923238245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N10To14S03G0B0.lowPanels =
      [some ⟨⟨1065, 4096⟩, ⟨3, 10⟩, [(⟨false, 1538881721278461⟩, ⟨false, 1126180374075335⟩), (⟨false, 1189717093827411⟩, ⟨false, 803062195503881⟩), (⟨false, 913545627037885⟩, ⟨false, 573154997482485⟩), (⟨false, 697369816111602⟩, ⟨false, 409427073892413⟩), (⟨false, 529777094502066⟩, ⟨false, 292726587799057⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S03G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ supCol3N10To14S03G0B0.c
      ⟨⟨false, 2429725786483996601⟩, ⟨false, 2429725786483996601⟩⟩ ⟨⟨false, 1987966080086377575⟩, ⟨false, 1987966080086377575⟩⟩ ⟨⟨false, 14134512653237048⟩, ⟨false, 14134512653237048⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S03G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨163, 256⟩, [⟨false, 585379269853664⟩, ⟨false, 353660359674592⟩, ⟨false, 216102058517101⟩, ⟨false, 133399616469093⟩, ⟨false, 83116645238514⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S03G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ supCol3N10To14S03G0B0.c
      ⟨⟨false, 2429725786483996601⟩, ⟨false, 2429725786483996601⟩⟩ ⟨⟨false, 1987966080086377575⟩, ⟨false, 1987966080086377575⟩⟩ ⟨⟨false, 14134512653237048⟩, ⟨false, 14134512653237048⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S03G0B0.highPanels =
      [some ⟨⟨163, 256⟩, ⟨16001, 16384⟩, [⟨false, 11998925091321272⟩, ⟨false, 10910224732390304⟩, ⟨false, 9997150947382533⟩, ⟨false, 9220766584522367⟩, ⟨false, 8553278059070596⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S03G0B0_high2 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ supCol3N10To14S03G0B0.c
      ⟨⟨false, 2429725786483996601⟩, ⟨false, 2429725786483996601⟩⟩ ⟨⟨false, 1987966080086377575⟩, ⟨false, 1987966080086377575⟩⟩ ⟨⟨false, 14134512653237048⟩, ⟨false, 14134512653237048⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N10To14S03G0B0.highPanels =
      [some ⟨⟨16001, 16384⟩, ⟨1023, 1024⟩, [⟨false, 311645618855573⟩, ⟨false, 311362793393403⟩, ⟨false, 311080224601751⟩, ⟨false, 310797912247681⟩, ⟨false, 310515856098470⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S03G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ ⟨11862671, 12500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨86323, 100000⟩ ⟨1, 1⟩ supCol3N10To14S03G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨313, 2560⟩, [(⟨false, 4758106894275834⟩, ⟨false, 108017363398824570⟩), (⟨false, 5044872098641211⟩, ⟨false, 106107814224932030⟩), (⟨false, 5306506842439441⟩, ⟨false, 104265580326244512⟩), (⟨false, 5544826124451053⟩, ⟨false, 102487731159994704⟩), (⟨false, 5761525459510901⟩, ⟨false, 100771406410850956⟩)]⟩,
      some ⟨⟨313, 2560⟩, ⟨1065, 4096⟩, [(⟨false, 11902918984967625⟩, ⟨false, 30614752287336949⟩), (⟨false, 11169743697597582⟩, ⟨false, 26981006910354081⟩), (⟨false, 10441542749930557⟩, ⟨false, 23844973659885008⟩), (⟨false, 9734459092517950⟩, ⟨false, 21128751904034538⟩), (⟨false, 9058198594676988⟩, ⟨false, 18768042767140682⟩)]⟩,
      some ⟨⟨1065, 4096⟩, ⟨3, 10⟩, [(⟨false, 1538881721278461⟩, ⟨false, 1126180374075335⟩), (⟨false, 1189717093827411⟩, ⟨false, 803062195503881⟩), (⟨false, 913545627037885⟩, ⟨false, 573154997482485⟩), (⟨false, 697369816111602⟩, ⟨false, 409427073892413⟩), (⟨false, 529777094502066⟩, ⟨false, 292726587799057⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨163, 256⟩, [⟨false, 585379269853664⟩, ⟨false, 353660359674592⟩, ⟨false, 216102058517101⟩, ⟨false, 133399616469093⟩, ⟨false, 83116645238514⟩]⟩,
      some ⟨⟨163, 256⟩, ⟨16001, 16384⟩, [⟨false, 11998925091321272⟩, ⟨false, 10910224732390304⟩, ⟨false, 9997150947382533⟩, ⟨false, 9220766584522367⟩, ⟨false, 8553278059070596⟩]⟩,
      some ⟨⟨16001, 16384⟩, ⟨1023, 1024⟩, [⟨false, 311645618855573⟩, ⟨false, 311362793393403⟩, ⟨false, 311080224601751⟩, ⟨false, 310797912247681⟩, ⟨false, 310515856098470⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S03G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ ⟨11862671, 12500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2429725786483996601⟩ ⟨86323, 100000⟩ ⟨1, 1⟩ supCol3N10To14S03G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N10To14S03G0B0_bds supCol3N10To14Sl01_a0_eq supCol3N10To14Sl01_endN_eq supCol3N10To14Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ supCol3N10To14S03G0B0.c ⟨⟨false, 2429725786483996601⟩, ⟨false, 2429725786483996601⟩⟩ ⟨⟨false, 1987966080086377575⟩, ⟨false, 1987966080086377575⟩⟩ ⟨⟨false, 14134512653237048⟩, ⟨false, 14134512653237048⟩⟩ ⟨⟨false, 127655722923238245⟩, ⟨false, 127655722923238245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S03G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S03G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ supCol3N10To14S03G0B0.c ⟨⟨false, 2429725786483996601⟩, ⟨false, 2429725786483996601⟩⟩ ⟨⟨false, 1987966080086377575⟩, ⟨false, 1987966080086377575⟩⟩ ⟨⟨false, 14134512653237048⟩, ⟨false, 14134512653237048⟩⟩ ⟨⟨false, 127655722923238245⟩, ⟨false, 127655722923238245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S03G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S03G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ supCol3N10To14S03G0B0.c ⟨⟨false, 2429725786483996601⟩, ⟨false, 2429725786483996601⟩⟩ ⟨⟨false, 1987966080086377575⟩, ⟨false, 1987966080086377575⟩⟩ ⟨⟨false, 14134512653237048⟩, ⟨false, 14134512653237048⟩⟩ ⟨⟨false, 127655722923238245⟩, ⟨false, 127655722923238245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N10To14S03G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S03G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ supCol3N10To14S03G0B0.c ⟨⟨false, 2429725786483996601⟩, ⟨false, 2429725786483996601⟩⟩ ⟨⟨false, 1987966080086377575⟩, ⟨false, 1987966080086377575⟩⟩ ⟨⟨false, 14134512653237048⟩, ⟨false, 14134512653237048⟩⟩ ⟨⟨false, 127655722923238245⟩, ⟨false, 127655722923238245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N10To14S03G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ supCol3N10To14S03G0B0.c ⟨⟨false, 2429725786483996601⟩, ⟨false, 2429725786483996601⟩⟩ ⟨⟨false, 1987966080086377575⟩, ⟨false, 1987966080086377575⟩⟩ ⟨⟨false, 14134512653237048⟩, ⟨false, 14134512653237048⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S03G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S03G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ supCol3N10To14S03G0B0.c ⟨⟨false, 2429725786483996601⟩, ⟨false, 2429725786483996601⟩⟩ ⟨⟨false, 1987966080086377575⟩, ⟨false, 1987966080086377575⟩⟩ ⟨⟨false, 14134512653237048⟩, ⟨false, 14134512653237048⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S03G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S03G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ supCol3N10To14S03G0B0.c ⟨⟨false, 2429725786483996601⟩, ⟨false, 2429725786483996601⟩⟩ ⟨⟨false, 1987966080086377575⟩, ⟨false, 1987966080086377575⟩⟩ ⟨⟨false, 14134512653237048⟩, ⟨false, 14134512653237048⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N10To14S03G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S03G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ supCol3N10To14S03G0B0.c ⟨⟨false, 2429725786483996601⟩, ⟨false, 2429725786483996601⟩⟩ ⟨⟨false, 1987966080086377575⟩, ⟨false, 1987966080086377575⟩⟩ ⟨⟨false, 14134512653237048⟩, ⟨false, 14134512653237048⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N10To14S03G0B0.highPanels))) = []))))))))
    supCol3N10To14S03G0B0_fin

private theorem supCol3N10To14S03G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨14801, 12800⟩ ⟨3707, 3200⟩ ⟨3, 1⟩ ⟨11862671, 12500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2429725786483996601⟩ supCol3N10To14S03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N10To14S03G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N10To14S03G0B0] at hsc
  cases hsc with
  | head => exact supCol3N10To14S03G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N10To14Strip03_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip03 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N10To14Strip03_head supCol3N10To14Strip03_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N10To14S03G0] at hgrp
  cases hgrp with
  | head => exact supCol3N10To14S03G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N10To14Strip04_dbase :
    computeStripDBaseHi supCol3N10To14Strip04.rhoLo supCol3N10To14Strip04.rhoHi supCol3N10To14Strip04.R
      supCol3N10To14Strip04.bRhoHiHi supCol3N10To14Strip04.bRhoLoHi supCol3N10To14Strip04.sRhoLo = some ⟨false, 2433080902201631482⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Strip04_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip04 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S04G0_head :
    checkSupportHGroupHeader ⟨7441, 6400⟩ supCol3N10To14S04G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S04G0B0_bds :
    computeSubcellBounds ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ ⟨947705029, 1000000000⟩ ⟨false, 2433080902201631482⟩
      ⟨86009, 100000⟩ ⟨1, 1⟩ supCol3N10To14S04G0B0 =
      some (⟨⟨false, 2433080902201631482⟩, ⟨false, 2433080902201631482⟩⟩, ⟨⟨false, 2010200994818081054⟩, ⟨false, 2010200994818081054⟩⟩, ⟨⟨false, 14527603068672234⟩, ⟨false, 14527603068672234⟩⟩, ⟨⟨false, 129418646215545924⟩, ⟨false, 129418646215545924⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S04G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ supCol3N10To14S04G0B0.c
      ⟨⟨false, 2433080902201631482⟩, ⟨false, 2433080902201631482⟩⟩ ⟨⟨false, 2010200994818081054⟩, ⟨false, 2010200994818081054⟩⟩ ⟨⟨false, 14527603068672234⟩, ⟨false, 14527603068672234⟩⟩ ⟨⟨false, 129418646215545924⟩, ⟨false, 129418646215545924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S04G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨979, 10240⟩, [(⟨false, 2605840809063801⟩, ⟨false, 91693344123994187⟩), (⟨false, 2800775141555306⟩, ⟨false, 90612268316652861⟩), (⟨false, 2985788322342985⟩, ⟨false, 89555582721377159⟩), (⟨false, 3161316788466519⟩, ⟨false, 88522620963521182⟩), (⟨false, 3327783243851808⟩, ⟨false, 87512665463244421⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S04G0B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ supCol3N10To14S04G0B0.c
      ⟨⟨false, 2433080902201631482⟩, ⟨false, 2433080902201631482⟩⟩ ⟨⟨false, 2010200994818081054⟩, ⟨false, 2010200994818081054⟩⟩ ⟨⟨false, 14527603068672234⟩, ⟨false, 14527603068672234⟩⟩ ⟨⟨false, 129418646215545924⟩, ⟨false, 129418646215545924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S04G0B0.lowPanels =
      [some ⟨⟨979, 10240⟩, ⟨487, 2048⟩, [(⟨false, 12982877762422820⟩, ⟨false, 45636255320641745⟩), (⟨false, 12553954605655966⟩, ⟨false, 41482608093114950⟩), (⟨false, 12081923354989660⟩, ⟨false, 37795824345098279⟩), (⟨false, 11587053944416772⟩, ⟨false, 34513389515887037⟩), (⟨false, 11084122837226693⟩, ⟨false, 31582281156858790⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S04G0B0_low2 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ supCol3N10To14S04G0B0.c
      ⟨⟨false, 2433080902201631482⟩, ⟨false, 2433080902201631482⟩⟩ ⟨⟨false, 2010200994818081054⟩, ⟨false, 2010200994818081054⟩⟩ ⟨⟨false, 14527603068672234⟩, ⟨false, 14527603068672234⟩⟩ ⟨⟨false, 129418646215545924⟩, ⟨false, 129418646215545924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N10To14S04G0B0.lowPanels =
      [some ⟨⟨487, 2048⟩, ⟨3, 10⟩, [(⟨false, 2817322212354134⟩, ⟨false, 2423514759129815⟩), (⟨false, 2245114712705892⟩, ⟨false, 1791339686695724⟩), (⟨false, 1779040121591683⟩, ⟨false, 1326156326081398⟩), (⟨false, 1403598015065046⟩, ⟨false, 983282679773081⟩), (⟨false, 1103434476858897⟩, ⟨false, 730147696548598⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S04G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ supCol3N10To14S04G0B0.c
      ⟨⟨false, 2433080902201631482⟩, ⟨false, 2433080902201631482⟩⟩ ⟨⟨false, 2010200994818081054⟩, ⟨false, 2010200994818081054⟩⟩ ⟨⟨false, 14527603068672234⟩, ⟨false, 14527603068672234⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S04G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨313, 512⟩, [⟨false, 511201157965542⟩, ⟨false, 304882162001418⟩, ⟨false, 183513904156952⟩, ⟨false, 111319402731284⟩, ⟨false, 67972430168582⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S04G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ supCol3N10To14S04G0B0.c
      ⟨⟨false, 2433080902201631482⟩, ⟨false, 2433080902201631482⟩⟩ ⟨⟨false, 2010200994818081054⟩, ⟨false, 2010200994818081054⟩⟩ ⟨⟨false, 14527603068672234⟩, ⟨false, 14527603068672234⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S04G0B0.highPanels =
      [some ⟨⟨313, 512⟩, ⟨1745, 2048⟩, [⟨false, 4458842829930696⟩, ⟨false, 3681637676874125⟩, ⟨false, 3063664024169932⟩, ⟨false, 2566433965177807⟩, ⟨false, 2162281977535111⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S04G0B0_high2 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ supCol3N10To14S04G0B0.c
      ⟨⟨false, 2433080902201631482⟩, ⟨false, 2433080902201631482⟩⟩ ⟨⟨false, 2010200994818081054⟩, ⟨false, 2010200994818081054⟩⟩ ⟨⟨false, 14527603068672234⟩, ⟨false, 14527603068672234⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N10To14S04G0B0.highPanels =
      [some ⟨⟨1745, 2048⟩, ⟨1023, 1024⟩, [⟨false, 8058371738995738⟩, ⟨false, 7734490933410675⟩, ⟨false, 7429918966351027⟩, ⟨false, 7142935338509013⟩, ⟨false, 6872794234979737⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S04G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ ⟨947705029, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨86009, 100000⟩ ⟨1, 1⟩ supCol3N10To14S04G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨979, 10240⟩, [(⟨false, 2605840809063801⟩, ⟨false, 91693344123994187⟩), (⟨false, 2800775141555306⟩, ⟨false, 90612268316652861⟩), (⟨false, 2985788322342985⟩, ⟨false, 89555582721377159⟩), (⟨false, 3161316788466519⟩, ⟨false, 88522620963521182⟩), (⟨false, 3327783243851808⟩, ⟨false, 87512665463244421⟩)]⟩,
      some ⟨⟨979, 10240⟩, ⟨487, 2048⟩, [(⟨false, 12982877762422820⟩, ⟨false, 45636255320641745⟩), (⟨false, 12553954605655966⟩, ⟨false, 41482608093114950⟩), (⟨false, 12081923354989660⟩, ⟨false, 37795824345098279⟩), (⟨false, 11587053944416772⟩, ⟨false, 34513389515887037⟩), (⟨false, 11084122837226693⟩, ⟨false, 31582281156858790⟩)]⟩,
      some ⟨⟨487, 2048⟩, ⟨3, 10⟩, [(⟨false, 2817322212354134⟩, ⟨false, 2423514759129815⟩), (⟨false, 2245114712705892⟩, ⟨false, 1791339686695724⟩), (⟨false, 1779040121591683⟩, ⟨false, 1326156326081398⟩), (⟨false, 1403598015065046⟩, ⟨false, 983282679773081⟩), (⟨false, 1103434476858897⟩, ⟨false, 730147696548598⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨313, 512⟩, [⟨false, 511201157965542⟩, ⟨false, 304882162001418⟩, ⟨false, 183513904156952⟩, ⟨false, 111319402731284⟩, ⟨false, 67972430168582⟩]⟩,
      some ⟨⟨313, 512⟩, ⟨1745, 2048⟩, [⟨false, 4458842829930696⟩, ⟨false, 3681637676874125⟩, ⟨false, 3063664024169932⟩, ⟨false, 2566433965177807⟩, ⟨false, 2162281977535111⟩]⟩,
      some ⟨⟨1745, 2048⟩, ⟨1023, 1024⟩, [⟨false, 8058371738995738⟩, ⟨false, 7734490933410675⟩, ⟨false, 7429918966351027⟩, ⟨false, 7142935338509013⟩, ⟨false, 6872794234979737⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S04G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ ⟨947705029, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2433080902201631482⟩ ⟨86009, 100000⟩ ⟨1, 1⟩ supCol3N10To14S04G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N10To14S04G0B0_bds supCol3N10To14Sl01_a0_eq supCol3N10To14Sl01_endN_eq supCol3N10To14Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ supCol3N10To14S04G0B0.c ⟨⟨false, 2433080902201631482⟩, ⟨false, 2433080902201631482⟩⟩ ⟨⟨false, 2010200994818081054⟩, ⟨false, 2010200994818081054⟩⟩ ⟨⟨false, 14527603068672234⟩, ⟨false, 14527603068672234⟩⟩ ⟨⟨false, 129418646215545924⟩, ⟨false, 129418646215545924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S04G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S04G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ supCol3N10To14S04G0B0.c ⟨⟨false, 2433080902201631482⟩, ⟨false, 2433080902201631482⟩⟩ ⟨⟨false, 2010200994818081054⟩, ⟨false, 2010200994818081054⟩⟩ ⟨⟨false, 14527603068672234⟩, ⟨false, 14527603068672234⟩⟩ ⟨⟨false, 129418646215545924⟩, ⟨false, 129418646215545924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S04G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S04G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ supCol3N10To14S04G0B0.c ⟨⟨false, 2433080902201631482⟩, ⟨false, 2433080902201631482⟩⟩ ⟨⟨false, 2010200994818081054⟩, ⟨false, 2010200994818081054⟩⟩ ⟨⟨false, 14527603068672234⟩, ⟨false, 14527603068672234⟩⟩ ⟨⟨false, 129418646215545924⟩, ⟨false, 129418646215545924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N10To14S04G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S04G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ supCol3N10To14S04G0B0.c ⟨⟨false, 2433080902201631482⟩, ⟨false, 2433080902201631482⟩⟩ ⟨⟨false, 2010200994818081054⟩, ⟨false, 2010200994818081054⟩⟩ ⟨⟨false, 14527603068672234⟩, ⟨false, 14527603068672234⟩⟩ ⟨⟨false, 129418646215545924⟩, ⟨false, 129418646215545924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N10To14S04G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ supCol3N10To14S04G0B0.c ⟨⟨false, 2433080902201631482⟩, ⟨false, 2433080902201631482⟩⟩ ⟨⟨false, 2010200994818081054⟩, ⟨false, 2010200994818081054⟩⟩ ⟨⟨false, 14527603068672234⟩, ⟨false, 14527603068672234⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S04G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S04G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ supCol3N10To14S04G0B0.c ⟨⟨false, 2433080902201631482⟩, ⟨false, 2433080902201631482⟩⟩ ⟨⟨false, 2010200994818081054⟩, ⟨false, 2010200994818081054⟩⟩ ⟨⟨false, 14527603068672234⟩, ⟨false, 14527603068672234⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S04G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S04G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ supCol3N10To14S04G0B0.c ⟨⟨false, 2433080902201631482⟩, ⟨false, 2433080902201631482⟩⟩ ⟨⟨false, 2010200994818081054⟩, ⟨false, 2010200994818081054⟩⟩ ⟨⟨false, 14527603068672234⟩, ⟨false, 14527603068672234⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N10To14S04G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S04G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ supCol3N10To14S04G0B0.c ⟨⟨false, 2433080902201631482⟩, ⟨false, 2433080902201631482⟩⟩ ⟨⟨false, 2010200994818081054⟩, ⟨false, 2010200994818081054⟩⟩ ⟨⟨false, 14527603068672234⟩, ⟨false, 14527603068672234⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N10To14S04G0B0.highPanels))) = []))))))))
    supCol3N10To14S04G0B0_fin

private theorem supCol3N10To14S04G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨3707, 3200⟩ ⟨7441, 6400⟩ ⟨3, 1⟩ ⟨947705029, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2433080902201631482⟩ supCol3N10To14S04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N10To14S04G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N10To14S04G0B0] at hsc
  cases hsc with
  | head => exact supCol3N10To14S04G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N10To14Strip04_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip04 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N10To14Strip04_head supCol3N10To14Strip04_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N10To14S04G0] at hgrp
  cases hgrp with
  | head => exact supCol3N10To14S04G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N10To14Strip05_dbase :
    computeStripDBaseHi supCol3N10To14Strip05.rhoLo supCol3N10To14Strip05.rhoHi supCol3N10To14Strip05.R
      supCol3N10To14Strip05.bRhoHiHi supCol3N10To14Strip05.bRhoLoHi supCol3N10To14Strip05.sRhoLo = some ⟨false, 2436438889846734339⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Strip05_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip05 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S05G0_head :
    checkSupportHGroupHeader ⟨1867, 1600⟩ supCol3N10To14S05G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S05G0B0_bds :
    computeSubcellBounds ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ ⟨946398869, 1000000000⟩ ⟨false, 2436438889846734339⟩
      ⟨42849, 50000⟩ ⟨1, 1⟩ supCol3N10To14S05G0B0 =
      some (⟨⟨false, 2436438889846734339⟩, ⟨false, 2436438889846734339⟩⟩, ⟨⟨false, 2032435909549784533⟩, ⟨false, 2032435909549784533⟩⟩, ⟨⟨false, 14921572766587542⟩, ⟨false, 14921572766587542⟩⟩, ⟨⟨false, 131161740325274204⟩, ⟨false, 131161740325274204⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S05G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ supCol3N10To14S05G0B0.c
      ⟨⟨false, 2436438889846734339⟩, ⟨false, 2436438889846734339⟩⟩ ⟨⟨false, 2032435909549784533⟩, ⟨false, 2032435909549784533⟩⟩ ⟨⟨false, 14921572766587542⟩, ⟨false, 14921572766587542⟩⟩ ⟨⟨false, 131161740325274204⟩, ⟨false, 131161740325274204⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S05G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨313, 2560⟩, [(⟨false, 4787843708483897⟩, ⟨false, 108343729681333666⟩), (⟨false, 5079334336882966⟩, ⟨false, 106454218927617164⟩), (⟨false, 5345782560719438⟩, ⟨false, 104630294959470027⟩), (⟨false, 5588962729100928⟩, ⟨false, 102869205896995426⟩), (⟨false, 5810541289960412⟩, ⟨false, 101168174405056560⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S05G0B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ supCol3N10To14S05G0B0.c
      ⟨⟨false, 2436438889846734339⟩, ⟨false, 2436438889846734339⟩⟩ ⟨⟨false, 2032435909549784533⟩, ⟨false, 2032435909549784533⟩⟩ ⟨⟨false, 14921572766587542⟩, ⟨false, 14921572766587542⟩⟩ ⟨⟨false, 131161740325274204⟩, ⟨false, 131161740325274204⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S05G0B0.lowPanels =
      [some ⟨⟨313, 2560⟩, ⟨1065, 4096⟩, [(⟨false, 12177389145465361⟩, ⟨false, 31277924886453367⟩), (⟨false, 11451794102314774⟩, ⟨false, 27610031768719935⟩), (⟨false, 10726912540583787⟩, ⟨false, 24438818969509923⟩), (⟨false, 10019572364308283⟩, ⟨false, 21687425516487432⟩), (⟨false, 9340084487018799⟩, ⟨false, 19292254174886697⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S05G0B0_low2 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ supCol3N10To14S05G0B0.c
      ⟨⟨false, 2436438889846734339⟩, ⟨false, 2436438889846734339⟩⟩ ⟨⟨false, 2032435909549784533⟩, ⟨false, 2032435909549784533⟩⟩ ⟨⟨false, 14921572766587542⟩, ⟨false, 14921572766587542⟩⟩ ⟨⟨false, 131161740325274204⟩, ⟨false, 131161740325274204⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N10To14S05G0B0.lowPanels =
      [some ⟨⟨1065, 4096⟩, ⟨3, 10⟩, [(⟨false, 1623539916942929⟩, ⟨false, 1191858552778228⟩), (⟨false, 1263618133247700⟩, ⟨false, 854590596636782⟩), (⟨false, 976488569490924⟩, ⟨false, 613282417617364⟩), (⟨false, 750135987418830⟩, ⟨false, 440485780491810⟩), (⟨false, 573436322578867⟩, ⟨false, 316644464835978⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S05G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ supCol3N10To14S05G0B0.c
      ⟨⟨false, 2436438889846734339⟩, ⟨false, 2436438889846734339⟩⟩ ⟨⟨false, 2032435909549784533⟩, ⟨false, 2032435909549784533⟩⟩ ⟨⟨false, 14921572766587542⟩, ⟨false, 14921572766587542⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S05G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨159, 256⟩, [⟨false, 621636625640514⟩, ⟨false, 375591506568172⟩, ⟨false, 229174963200174⟩, ⟨false, 141064448838320⟩, ⟨false, 87520084973061⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S05G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ supCol3N10To14S05G0B0.c
      ⟨⟨false, 2436438889846734339⟩, ⟨false, 2436438889846734339⟩⟩ ⟨⟨false, 2032435909549784533⟩, ⟨false, 2032435909549784533⟩⟩ ⟨⟨false, 14921572766587542⟩, ⟨false, 14921572766587542⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S05G0B0.highPanels =
      [some ⟨⟨159, 256⟩, ⟨7821, 8192⟩, [⟨false, 10599724347085990⟩, ⟨false, 9530952152117706⟩, ⟨false, 8637773175373654⟩, ⟨false, 7880786498238929⟩, ⟨false, 7232108121671404⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S05G0B0_high2 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ supCol3N10To14S05G0B0.c
      ⟨⟨false, 2436438889846734339⟩, ⟨false, 2436438889846734339⟩⟩ ⟨⟨false, 2032435909549784533⟩, ⟨false, 2032435909549784533⟩⟩ ⟨⟨false, 14921572766587542⟩, ⟨false, 14921572766587542⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N10To14S05G0B0.highPanels =
      [some ⟨⟨7821, 8192⟩, ⟨1023, 1024⟩, [⟨false, 1112241444089564⟩, ⟨false, 1105504904755383⟩, ⟨false, 1098816976336918⟩, ⟨false, 1092177291000945⟩, ⟨false, 1085585483728860⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S05G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ ⟨946398869, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨42849, 50000⟩ ⟨1, 1⟩ supCol3N10To14S05G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨313, 2560⟩, [(⟨false, 4787843708483897⟩, ⟨false, 108343729681333666⟩), (⟨false, 5079334336882966⟩, ⟨false, 106454218927617164⟩), (⟨false, 5345782560719438⟩, ⟨false, 104630294959470027⟩), (⟨false, 5588962729100928⟩, ⟨false, 102869205896995426⟩), (⟨false, 5810541289960412⟩, ⟨false, 101168174405056560⟩)]⟩,
      some ⟨⟨313, 2560⟩, ⟨1065, 4096⟩, [(⟨false, 12177389145465361⟩, ⟨false, 31277924886453367⟩), (⟨false, 11451794102314774⟩, ⟨false, 27610031768719935⟩), (⟨false, 10726912540583787⟩, ⟨false, 24438818969509923⟩), (⟨false, 10019572364308283⟩, ⟨false, 21687425516487432⟩), (⟨false, 9340084487018799⟩, ⟨false, 19292254174886697⟩)]⟩,
      some ⟨⟨1065, 4096⟩, ⟨3, 10⟩, [(⟨false, 1623539916942929⟩, ⟨false, 1191858552778228⟩), (⟨false, 1263618133247700⟩, ⟨false, 854590596636782⟩), (⟨false, 976488569490924⟩, ⟨false, 613282417617364⟩), (⟨false, 750135987418830⟩, ⟨false, 440485780491810⟩), (⟨false, 573436322578867⟩, ⟨false, 316644464835978⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨159, 256⟩, [⟨false, 621636625640514⟩, ⟨false, 375591506568172⟩, ⟨false, 229174963200174⟩, ⟨false, 141064448838320⟩, ⟨false, 87520084973061⟩]⟩,
      some ⟨⟨159, 256⟩, ⟨7821, 8192⟩, [⟨false, 10599724347085990⟩, ⟨false, 9530952152117706⟩, ⟨false, 8637773175373654⟩, ⟨false, 7880786498238929⟩, ⟨false, 7232108121671404⟩]⟩,
      some ⟨⟨7821, 8192⟩, ⟨1023, 1024⟩, [⟨false, 1112241444089564⟩, ⟨false, 1105504904755383⟩, ⟨false, 1098816976336918⟩, ⟨false, 1092177291000945⟩, ⟨false, 1085585483728860⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S05G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ ⟨946398869, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2436438889846734339⟩ ⟨42849, 50000⟩ ⟨1, 1⟩ supCol3N10To14S05G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N10To14S05G0B0_bds supCol3N10To14Sl01_a0_eq supCol3N10To14Sl01_endN_eq supCol3N10To14Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ supCol3N10To14S05G0B0.c ⟨⟨false, 2436438889846734339⟩, ⟨false, 2436438889846734339⟩⟩ ⟨⟨false, 2032435909549784533⟩, ⟨false, 2032435909549784533⟩⟩ ⟨⟨false, 14921572766587542⟩, ⟨false, 14921572766587542⟩⟩ ⟨⟨false, 131161740325274204⟩, ⟨false, 131161740325274204⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S05G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S05G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ supCol3N10To14S05G0B0.c ⟨⟨false, 2436438889846734339⟩, ⟨false, 2436438889846734339⟩⟩ ⟨⟨false, 2032435909549784533⟩, ⟨false, 2032435909549784533⟩⟩ ⟨⟨false, 14921572766587542⟩, ⟨false, 14921572766587542⟩⟩ ⟨⟨false, 131161740325274204⟩, ⟨false, 131161740325274204⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S05G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S05G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ supCol3N10To14S05G0B0.c ⟨⟨false, 2436438889846734339⟩, ⟨false, 2436438889846734339⟩⟩ ⟨⟨false, 2032435909549784533⟩, ⟨false, 2032435909549784533⟩⟩ ⟨⟨false, 14921572766587542⟩, ⟨false, 14921572766587542⟩⟩ ⟨⟨false, 131161740325274204⟩, ⟨false, 131161740325274204⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N10To14S05G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S05G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ supCol3N10To14S05G0B0.c ⟨⟨false, 2436438889846734339⟩, ⟨false, 2436438889846734339⟩⟩ ⟨⟨false, 2032435909549784533⟩, ⟨false, 2032435909549784533⟩⟩ ⟨⟨false, 14921572766587542⟩, ⟨false, 14921572766587542⟩⟩ ⟨⟨false, 131161740325274204⟩, ⟨false, 131161740325274204⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N10To14S05G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ supCol3N10To14S05G0B0.c ⟨⟨false, 2436438889846734339⟩, ⟨false, 2436438889846734339⟩⟩ ⟨⟨false, 2032435909549784533⟩, ⟨false, 2032435909549784533⟩⟩ ⟨⟨false, 14921572766587542⟩, ⟨false, 14921572766587542⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S05G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S05G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ supCol3N10To14S05G0B0.c ⟨⟨false, 2436438889846734339⟩, ⟨false, 2436438889846734339⟩⟩ ⟨⟨false, 2032435909549784533⟩, ⟨false, 2032435909549784533⟩⟩ ⟨⟨false, 14921572766587542⟩, ⟨false, 14921572766587542⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S05G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S05G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ supCol3N10To14S05G0B0.c ⟨⟨false, 2436438889846734339⟩, ⟨false, 2436438889846734339⟩⟩ ⟨⟨false, 2032435909549784533⟩, ⟨false, 2032435909549784533⟩⟩ ⟨⟨false, 14921572766587542⟩, ⟨false, 14921572766587542⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N10To14S05G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S05G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ supCol3N10To14S05G0B0.c ⟨⟨false, 2436438889846734339⟩, ⟨false, 2436438889846734339⟩⟩ ⟨⟨false, 2032435909549784533⟩, ⟨false, 2032435909549784533⟩⟩ ⟨⟨false, 14921572766587542⟩, ⟨false, 14921572766587542⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N10To14S05G0B0.highPanels))) = []))))))))
    supCol3N10To14S05G0B0_fin

private theorem supCol3N10To14S05G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨7441, 6400⟩ ⟨1867, 1600⟩ ⟨3, 1⟩ ⟨946398869, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2436438889846734339⟩ supCol3N10To14S05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N10To14S05G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N10To14S05G0B0] at hsc
  cases hsc with
  | head => exact supCol3N10To14S05G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N10To14Strip05_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip05 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N10To14Strip05_head supCol3N10To14Strip05_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N10To14S05G0] at hgrp
  cases hgrp with
  | head => exact supCol3N10To14S05G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N10To14Strip06_dbase :
    computeStripDBaseHi supCol3N10To14Strip06.rhoLo supCol3N10To14Strip06.rhoHi supCol3N10To14Strip06.R
      supCol3N10To14Strip06.bRhoHiHi supCol3N10To14Strip06.bRhoLoHi supCol3N10To14Strip06.sRhoLo = some ⟨false, 2443163454402149372⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Strip06_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip06 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S06G0_head :
    checkSupportHGroupHeader ⟨3761, 3200⟩ supCol3N10To14S06G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S06G0B0_bds :
    computeSubcellBounds ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ ⟨943793999, 1000000000⟩ ⟨false, 2443163454402149372⟩
      ⟨85083, 100000⟩ ⟨1, 1⟩ supCol3N10To14S06G0B0 =
      some (⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩, ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩, ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩, ⟨⟨false, 134591530620682169⟩, ⟨false, 134591530620682169⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S06G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c
      ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 134591530620682169⟩, ⟨false, 134591530620682169⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S06G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨353, 5120⟩, [(⟨false, 1090825800132853⟩, ⟨false, 70794063143143669⟩), (⟨false, 1185479599247521⟩, ⟨false, 70336329734148015⟩), (⟨false, 1277739773620018⟩, ⟨false, 69884036972294994⟩), (⟨false, 1367660417928946⟩, ⟨false, 69437107276537570⟩), (⟨false, 1455293638443004⟩, ⟨false, 68995464270016759⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S06G0B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c
      ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 134591530620682169⟩, ⟨false, 134591530620682169⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S06G0B0.lowPanels =
      [some ⟨⟨353, 5120⟩, ⟨4233, 20480⟩, [(⟨false, 12432874875834520⟩, ⟨false, 64071436312683967⟩), (⟨false, 12412071176384404⟩, ⟨false, 59937053925964520⟩), (⟨false, 12316504394158465⟩, ⟨false, 56160258256250522⟩), (⟨false, 12163723295446219⟩, ⟨false, 52703184519188237⟩), (⟨false, 11967857863317637⟩, ⟨false, 49532372461186164⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S06G0B0_low2 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c
      ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 134591530620682169⟩, ⟨false, 134591530620682169⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N10To14S06G0B0.lowPanels =
      [some ⟨⟨4233, 20480⟩, ⟨3, 10⟩, [(⟨false, 5431824441212683⟩, ⟨false, 5936346614022155⟩), (⟨false, 4550917662320936⟩, ⟨false, 4633212288812930⟩), (⟨false, 3795417684363464⟩, ⟨false, 3625345761303536⟩), (⟨false, 3154631694463178⟩, ⟨false, 2843610876298288⟩), (⟨false, 2615594770709773⟩, ⟨false, 2235599779934712⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S06G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c
      ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S06G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨183, 320⟩, [⟨false, 559067670236601⟩, ⟨false, 337397883413487⟩, ⟨false, 205347278321794⟩, ⟨false, 125862519769650⟩, ⟨false, 77603281288926⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S06G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c
      ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S06G0B0.highPanels =
      [some ⟨⟨183, 320⟩, ⟨12353, 16384⟩, [⟨false, 619947734214421⟩, ⟨false, 421712699581950⟩, ⟨false, 289315444824581⟩, ⟨false, 199938580777121⟩, ⟨false, 139050522007147⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S06G0B0_high2 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c
      ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N10To14S06G0B0.highPanels =
      [some ⟨⟨12353, 16384⟩, ⟨7819, 8192⟩, [⟨false, 10319241196499086⟩, ⟨false, 9426673296995240⟩, ⟨false, 8648257975851757⟩, ⟨false, 7965871936609324⟩, ⟨false, 7364683674643278⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S06G0B0_high3 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c
      ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supCol3N10To14S06G0B0.highPanels =
      [some ⟨⟨7819, 8192⟩, ⟨1023, 1024⟩, [⟨false, 1129699134647866⟩, ⟨false, 1123408284168507⟩, ⟨false, 1117163126382683⟩, ⟨false, 1110963296449952⟩, ⟨false, 1104808432568610⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S06G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ ⟨943793999, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨85083, 100000⟩ ⟨1, 1⟩ supCol3N10To14S06G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨353, 5120⟩, [(⟨false, 1090825800132853⟩, ⟨false, 70794063143143669⟩), (⟨false, 1185479599247521⟩, ⟨false, 70336329734148015⟩), (⟨false, 1277739773620018⟩, ⟨false, 69884036972294994⟩), (⟨false, 1367660417928946⟩, ⟨false, 69437107276537570⟩), (⟨false, 1455293638443004⟩, ⟨false, 68995464270016759⟩)]⟩,
      some ⟨⟨353, 5120⟩, ⟨4233, 20480⟩, [(⟨false, 12432874875834520⟩, ⟨false, 64071436312683967⟩), (⟨false, 12412071176384404⟩, ⟨false, 59937053925964520⟩), (⟨false, 12316504394158465⟩, ⟨false, 56160258256250522⟩), (⟨false, 12163723295446219⟩, ⟨false, 52703184519188237⟩), (⟨false, 11967857863317637⟩, ⟨false, 49532372461186164⟩)]⟩,
      some ⟨⟨4233, 20480⟩, ⟨3, 10⟩, [(⟨false, 5431824441212683⟩, ⟨false, 5936346614022155⟩), (⟨false, 4550917662320936⟩, ⟨false, 4633212288812930⟩), (⟨false, 3795417684363464⟩, ⟨false, 3625345761303536⟩), (⟨false, 3154631694463178⟩, ⟨false, 2843610876298288⟩), (⟨false, 2615594770709773⟩, ⟨false, 2235599779934712⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨183, 320⟩, [⟨false, 559067670236601⟩, ⟨false, 337397883413487⟩, ⟨false, 205347278321794⟩, ⟨false, 125862519769650⟩, ⟨false, 77603281288926⟩]⟩,
      some ⟨⟨183, 320⟩, ⟨12353, 16384⟩, [⟨false, 619947734214421⟩, ⟨false, 421712699581950⟩, ⟨false, 289315444824581⟩, ⟨false, 199938580777121⟩, ⟨false, 139050522007147⟩]⟩,
      some ⟨⟨12353, 16384⟩, ⟨7819, 8192⟩, [⟨false, 10319241196499086⟩, ⟨false, 9426673296995240⟩, ⟨false, 8648257975851757⟩, ⟨false, 7965871936609324⟩, ⟨false, 7364683674643278⟩]⟩,
      some ⟨⟨7819, 8192⟩, ⟨1023, 1024⟩, [⟨false, 1129699134647866⟩, ⟨false, 1123408284168507⟩, ⟨false, 1117163126382683⟩, ⟨false, 1110963296449952⟩, ⟨false, 1104808432568610⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S06G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ ⟨943793999, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2443163454402149372⟩ ⟨85083, 100000⟩ ⟨1, 1⟩ supCol3N10To14S06G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N10To14S06G0B0_bds supCol3N10To14Sl01_a0_eq supCol3N10To14Sl01_endN_eq supCol3N10To14Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 134591530620682169⟩, ⟨false, 134591530620682169⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S06G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S06G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 134591530620682169⟩, ⟨false, 134591530620682169⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S06G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S06G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 134591530620682169⟩, ⟨false, 134591530620682169⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N10To14S06G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S06G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 134591530620682169⟩, ⟨false, 134591530620682169⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N10To14S06G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S06G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S06G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S06G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S06G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N10To14S06G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S06G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (supCol3N10To14S06G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S06G0B0_high3 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ supCol3N10To14S06G0B0.c ⟨⟨false, 2443163454402149372⟩, ⟨false, 2443163454402149372⟩⟩ ⟨⟨false, 2076905739013191486⟩, ⟨false, 2076905739013191486⟩⟩ ⟨⟨false, 15712153899840134⟩, ⟨false, 15712153899840134⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 (supCol3N10To14S06G0B0.highPanels))) = []))))))))))
    supCol3N10To14S06G0B0_fin

private theorem supCol3N10To14S06G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨1867, 1600⟩ ⟨3761, 3200⟩ ⟨3, 1⟩ ⟨943793999, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2443163454402149372⟩ supCol3N10To14S06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N10To14S06G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N10To14S06G0B0] at hsc
  cases hsc with
  | head => exact supCol3N10To14S06G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N10To14Strip06_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip06 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N10To14Strip06_head supCol3N10To14Strip06_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N10To14S06G0] at hgrp
  cases hgrp with
  | head => exact supCol3N10To14S06G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
