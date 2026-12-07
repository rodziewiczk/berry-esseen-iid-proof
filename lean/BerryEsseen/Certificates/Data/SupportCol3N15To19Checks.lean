module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N15To19Data

/-!
# Bounded-Support Prawitz Cover `15 ≤ n ≤ 19` on `[23/20, 33/25]` (`R = 3`) — Kernel Verification

Verifies all subcells, `h`-groups, `ρ`-strips, and full cover via modular 16-panel
C++ kernel definitional reduction (`prawitz_kernel_eq_rfl` / `prawitz_kernel_rfl`).
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N15To19_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19Strip00_dbase :
    computeStripDBaseHi supCol3N15To19Strip00.rhoLo supCol3N15To19Strip00.rhoHi supCol3N15To19Strip00.R
      supCol3N15To19Strip00.bRhoHiHi supCol3N15To19Strip00.bRhoLoHi supCol3N15To19Strip00.sRhoLo = some ⟨false, 2427242367045878846⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19Strip00_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip00 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S00G0_head :
    checkSupportHGroupHeader ⟨3697, 3200⟩ supCol3N15To19S00G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S00G0B0_bds :
    computeSubcellBounds ⟨23, 20⟩ ⟨3697, 3200⟩ ⟨3, 1⟩ ⟨949984657, 1000000000⟩ ⟨false, 2427242367045878846⟩
      ⟨21639, 25000⟩ ⟨1, 1⟩ supCol3N15To19S00G0B0 =
      some (⟨⟨false, 2427242367045878846⟩, ⟨false, 2427242367045878846⟩⟩, ⟨⟨false, 1971495772877708331⟩, ⟨false, 1971495772877708331⟩⟩, ⟨⟨false, 13843901095194937⟩, ⟨false, 13843901095194937⟩⟩, ⟨⟨false, 126336579343832654⟩, ⟨false, 126336579343832654⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S00G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨23, 20⟩ ⟨3697, 3200⟩ ⟨3, 1⟩ supCol3N15To19S00G0B0.c
      ⟨⟨false, 2427242367045878846⟩, ⟨false, 2427242367045878846⟩⟩ ⟨⟨false, 1971495772877708331⟩, ⟨false, 1971495772877708331⟩⟩ ⟨⟨false, 13843901095194937⟩, ⟨false, 13843901095194937⟩⟩ ⟨⟨false, 126336579343832654⟩, ⟨false, 126336579343832654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1469, 12800⟩, [(⟨false, 5166626829433554⟩, ⟨false, 96086404502747227⟩), (⟨false, 5340719622220086⟩, ⟨false, 94667336600577100⟩), (⟨false, 5500564565150705⟩, ⟨false, 93291311227282033⟩), (⟨false, 5647106733414966⟩, ⟨false, 91956696255631096⟩), (⟨false, 5781201563023424⟩, ⟨false, 90661868373748427⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S00G0B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨23, 20⟩ ⟨3697, 3200⟩ ⟨3, 1⟩ supCol3N15To19S00G0B0.c
      ⟨⟨false, 2427242367045878846⟩, ⟨false, 2427242367045878846⟩⟩ ⟨⟨false, 1971495772877708331⟩, ⟨false, 1971495772877708331⟩⟩ ⟨⟨false, 13843901095194937⟩, ⟨false, 13843901095194937⟩⟩ ⟨⟨false, 126336579343832654⟩, ⟨false, 126336579343832654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S00G0B0.lowPanels =
      [some ⟨⟨1469, 12800⟩, ⟨7, 25⟩, [(⟨false, 9448034014571751⟩, ⟨false, 19889966496011497⟩), (⟨false, 8784004789044937⟩, ⟨false, 17868884680289574⟩), (⟨false, 8170284816917897⟩, ⟨false, 16090239803120736⟩), (⟨false, 7603820549208622⟩, ⟨false, 14519451632176043⟩), (⟨false, 7081240016709162⟩, ⟨false, 13127700727437172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S00G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨23, 20⟩ ⟨3697, 3200⟩ ⟨3, 1⟩ supCol3N15To19S00G0B0.c
      ⟨⟨false, 2427242367045878846⟩, ⟨false, 2427242367045878846⟩⟩ ⟨⟨false, 1971495772877708331⟩, ⟨false, 1971495772877708331⟩⟩ ⟨⟨false, 13843901095194937⟩, ⟨false, 13843901095194937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S00G0B0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨41, 64⟩, [⟨false, 160362359102975⟩, ⟨false, 107734902474763⟩, ⟨false, 72667656466592⟩, ⟨false, 49164658970445⟩, ⟨false, 33411607769129⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S00G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨23, 20⟩ ⟨3697, 3200⟩ ⟨3, 1⟩ supCol3N15To19S00G0B0.c
      ⟨⟨false, 2427242367045878846⟩, ⟨false, 2427242367045878846⟩⟩ ⟨⟨false, 1971495772877708331⟩, ⟨false, 1971495772877708331⟩⟩ ⟨⟨false, 13843901095194937⟩, ⟨false, 13843901095194937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S00G0B0.highPanels =
      [some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 8193967252036370⟩, ⟨false, 7685412256217122⟩, ⟨false, 7235805503466860⟩, ⟨false, 6835798453331922⟩, ⟨false, 6478046237958951⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨23, 20⟩ ⟨3697, 3200⟩ ⟨3, 1⟩ ⟨949984657, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨21639, 25000⟩ ⟨1, 1⟩ supCol3N15To19S00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1469, 12800⟩, [(⟨false, 5166626829433554⟩, ⟨false, 96086404502747227⟩), (⟨false, 5340719622220086⟩, ⟨false, 94667336600577100⟩), (⟨false, 5500564565150705⟩, ⟨false, 93291311227282033⟩), (⟨false, 5647106733414966⟩, ⟨false, 91956696255631096⟩), (⟨false, 5781201563023424⟩, ⟨false, 90661868373748427⟩)]⟩,
      some ⟨⟨1469, 12800⟩, ⟨7, 25⟩, [(⟨false, 9448034014571751⟩, ⟨false, 19889966496011497⟩), (⟨false, 8784004789044937⟩, ⟨false, 17868884680289574⟩), (⟨false, 8170284816917897⟩, ⟨false, 16090239803120736⟩), (⟨false, 7603820549208622⟩, ⟨false, 14519451632176043⟩), (⟨false, 7081240016709162⟩, ⟨false, 13127700727437172⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨41, 64⟩, [⟨false, 160362359102975⟩, ⟨false, 107734902474763⟩, ⟨false, 72667656466592⟩, ⟨false, 49164658970445⟩, ⟨false, 33411607769129⟩]⟩,
      some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 8193967252036370⟩, ⟨false, 7685412256217122⟩, ⟨false, 7235805503466860⟩, ⟨false, 6835798453331922⟩, ⟨false, 6478046237958951⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S00G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨23, 20⟩ ⟨3697, 3200⟩ ⟨3, 1⟩ ⟨949984657, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2427242367045878846⟩ ⟨21639, 25000⟩ ⟨1, 1⟩ supCol3N15To19S00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N15To19S00G0B0_bds supCol3N15To19_a0_eq supCol3N15To19_endN_eq supCol3N15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨23, 20⟩ ⟨3697, 3200⟩ ⟨3, 1⟩ supCol3N15To19S00G0B0.c ⟨⟨false, 2427242367045878846⟩, ⟨false, 2427242367045878846⟩⟩ ⟨⟨false, 1971495772877708331⟩, ⟨false, 1971495772877708331⟩⟩ ⟨⟨false, 13843901095194937⟩, ⟨false, 13843901095194937⟩⟩ ⟨⟨false, 126336579343832654⟩, ⟨false, 126336579343832654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S00G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S00G0B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨23, 20⟩ ⟨3697, 3200⟩ ⟨3, 1⟩ supCol3N15To19S00G0B0.c ⟨⟨false, 2427242367045878846⟩, ⟨false, 2427242367045878846⟩⟩ ⟨⟨false, 1971495772877708331⟩, ⟨false, 1971495772877708331⟩⟩ ⟨⟨false, 13843901095194937⟩, ⟨false, 13843901095194937⟩⟩ ⟨⟨false, 126336579343832654⟩, ⟨false, 126336579343832654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S00G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S00G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨23, 20⟩ ⟨3697, 3200⟩ ⟨3, 1⟩ supCol3N15To19S00G0B0.c ⟨⟨false, 2427242367045878846⟩, ⟨false, 2427242367045878846⟩⟩ ⟨⟨false, 1971495772877708331⟩, ⟨false, 1971495772877708331⟩⟩ ⟨⟨false, 13843901095194937⟩, ⟨false, 13843901095194937⟩⟩ ⟨⟨false, 126336579343832654⟩, ⟨false, 126336579343832654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S00G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨23, 20⟩ ⟨3697, 3200⟩ ⟨3, 1⟩ supCol3N15To19S00G0B0.c ⟨⟨false, 2427242367045878846⟩, ⟨false, 2427242367045878846⟩⟩ ⟨⟨false, 1971495772877708331⟩, ⟨false, 1971495772877708331⟩⟩ ⟨⟨false, 13843901095194937⟩, ⟨false, 13843901095194937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S00G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨23, 20⟩ ⟨3697, 3200⟩ ⟨3, 1⟩ supCol3N15To19S00G0B0.c ⟨⟨false, 2427242367045878846⟩, ⟨false, 2427242367045878846⟩⟩ ⟨⟨false, 1971495772877708331⟩, ⟨false, 1971495772877708331⟩⟩ ⟨⟨false, 13843901095194937⟩, ⟨false, 13843901095194937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S00G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S00G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨23, 20⟩ ⟨3697, 3200⟩ ⟨3, 1⟩ supCol3N15To19S00G0B0.c ⟨⟨false, 2427242367045878846⟩, ⟨false, 2427242367045878846⟩⟩ ⟨⟨false, 1971495772877708331⟩, ⟨false, 1971495772877708331⟩⟩ ⟨⟨false, 13843901095194937⟩, ⟨false, 13843901095194937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S00G0B0.highPanels))) = []))))))
    supCol3N15To19S00G0B0_fin

private theorem supCol3N15To19S00G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨23, 20⟩ ⟨3697, 3200⟩ ⟨3, 1⟩ ⟨949984657, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2427242367045878846⟩ supCol3N15To19S00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N15To19S00G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N15To19S00G0B0] at hsc
  cases hsc with
  | head => exact supCol3N15To19S00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N15To19Strip00_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip00 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N15To19Strip00_head supCol3N15To19Strip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N15To19S00G0] at hgrp
  cases hgrp with
  | head => exact supCol3N15To19S00G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N15To19Strip01_dbase :
    computeStripDBaseHi supCol3N15To19Strip01.rhoLo supCol3N15To19Strip01.rhoHi supCol3N15To19Strip01.R
      supCol3N15To19Strip01.bRhoHiHi supCol3N15To19Strip01.bRhoLoHi supCol3N15To19Strip01.sRhoLo = some ⟨false, 2431465117300570124⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19Strip01_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip01 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S01G0_head :
    checkSupportHGroupHeader ⟨1857, 1600⟩ supCol3N15To19S01G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S01G0B0_bds :
    computeSubcellBounds ⟨3697, 3200⟩ ⟨1857, 1600⟩ ⟨3, 1⟩ ⟨948334809, 1000000000⟩ ⟨false, 2431465117300570124⟩
      ⟨1077, 1250⟩ ⟨1, 1⟩ supCol3N15To19S01G0B0 =
      some (⟨⟨false, 2431465117300570124⟩, ⟨false, 2431465117300570124⟩⟩, ⟨⟨false, 1999495295132446046⟩, ⟨false, 1999495295132446046⟩⟩, ⟨⟨false, 14338227608800598⟩, ⟨false, 14338227608800598⟩⟩, ⟨⟨false, 128572356858439129⟩, ⟨false, 128572356858439129⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S01G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨3697, 3200⟩ ⟨1857, 1600⟩ ⟨3, 1⟩ supCol3N15To19S01G0B0.c
      ⟨⟨false, 2431465117300570124⟩, ⟨false, 2431465117300570124⟩⟩ ⟨⟨false, 1999495295132446046⟩, ⟨false, 1999495295132446046⟩⟩ ⟨⟨false, 14338227608800598⟩, ⟨false, 14338227608800598⟩⟩ ⟨⟨false, 128572356858439129⟩, ⟨false, 128572356858439129⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S01G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3361, 25600⟩, [(⟨false, 6926224021123756⟩, ⟨false, 102278015879237913⟩), (⟨false, 7100706670006981⟩, ⟨false, 100461752885835549⟩), (⟨false, 7254349803871887⟩, ⟨false, 98714374380985771⟩), (⟨false, 7388939490912815⟩, ⟨false, 97032557716398419⟩), (⟨false, 7506109516868953⟩, ⟨false, 95413099858344301⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S01G0B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨3697, 3200⟩ ⟨1857, 1600⟩ ⟨3, 1⟩ supCol3N15To19S01G0B0.c
      ⟨⟨false, 2431465117300570124⟩, ⟨false, 2431465117300570124⟩⟩ ⟨⟨false, 1999495295132446046⟩, ⟨false, 1999495295132446046⟩⟩ ⟨⟨false, 14338227608800598⟩, ⟨false, 14338227608800598⟩⟩ ⟨⟨false, 128572356858439129⟩, ⟨false, 128572356858439129⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S01G0B0.lowPanels =
      [some ⟨⟨3361, 25600⟩, ⟨7, 25⟩, [(⟨false, 8061044419689684⟩, ⟨false, 13718056625762092⟩), (⟨false, 7387752570988860⟩, ⟨false, 12095746963620998⟩), (⟨false, 6771022499223578⟩, ⟨false, 10689980951214913⟩), (⟨false, 6207252901807673⟩, ⟨false, 9467868640862205⟩), (⟨false, 5692506565065885⟩, ⟨false, 8402170265306006⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S01G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨3697, 3200⟩ ⟨1857, 1600⟩ ⟨3, 1⟩ supCol3N15To19S01G0B0.c
      ⟨⟨false, 2431465117300570124⟩, ⟨false, 2431465117300570124⟩⟩ ⟨⟨false, 1999495295132446046⟩, ⟨false, 1999495295132446046⟩⟩ ⟨⟨false, 14338227608800598⟩, ⟨false, 14338227608800598⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S01G0B0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨41, 64⟩, [⟨false, 165866423296020⟩, ⟨false, 111494502652033⟩, ⟨false, 75261645197912⟩, ⟨false, 50951916780895⟩, ⟨false, 34642488248036⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S01G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨3697, 3200⟩ ⟨1857, 1600⟩ ⟨3, 1⟩ supCol3N15To19S01G0B0.c
      ⟨⟨false, 2431465117300570124⟩, ⟨false, 2431465117300570124⟩⟩ ⟨⟨false, 1999495295132446046⟩, ⟨false, 1999495295132446046⟩⟩ ⟨⟨false, 14338227608800598⟩, ⟨false, 14338227608800598⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S01G0B0.highPanels =
      [some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 8441794760936415⟩, ⟨false, 7927761444940268⟩, ⟨false, 7473327218590592⟩, ⟨false, 7068944946356626⟩, ⟨false, 6707390239071903⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S01G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨3697, 3200⟩ ⟨1857, 1600⟩ ⟨3, 1⟩ ⟨948334809, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨1077, 1250⟩ ⟨1, 1⟩ supCol3N15To19S01G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨3361, 25600⟩, [(⟨false, 6926224021123756⟩, ⟨false, 102278015879237913⟩), (⟨false, 7100706670006981⟩, ⟨false, 100461752885835549⟩), (⟨false, 7254349803871887⟩, ⟨false, 98714374380985771⟩), (⟨false, 7388939490912815⟩, ⟨false, 97032557716398419⟩), (⟨false, 7506109516868953⟩, ⟨false, 95413099858344301⟩)]⟩,
      some ⟨⟨3361, 25600⟩, ⟨7, 25⟩, [(⟨false, 8061044419689684⟩, ⟨false, 13718056625762092⟩), (⟨false, 7387752570988860⟩, ⟨false, 12095746963620998⟩), (⟨false, 6771022499223578⟩, ⟨false, 10689980951214913⟩), (⟨false, 6207252901807673⟩, ⟨false, 9467868640862205⟩), (⟨false, 5692506565065885⟩, ⟨false, 8402170265306006⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨41, 64⟩, [⟨false, 165866423296020⟩, ⟨false, 111494502652033⟩, ⟨false, 75261645197912⟩, ⟨false, 50951916780895⟩, ⟨false, 34642488248036⟩]⟩,
      some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 8441794760936415⟩, ⟨false, 7927761444940268⟩, ⟨false, 7473327218590592⟩, ⟨false, 7068944946356626⟩, ⟨false, 6707390239071903⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S01G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨3697, 3200⟩ ⟨1857, 1600⟩ ⟨3, 1⟩ ⟨948334809, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2431465117300570124⟩ ⟨1077, 1250⟩ ⟨1, 1⟩ supCol3N15To19S01G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N15To19S01G0B0_bds supCol3N15To19_a0_eq supCol3N15To19_endN_eq supCol3N15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨3697, 3200⟩ ⟨1857, 1600⟩ ⟨3, 1⟩ supCol3N15To19S01G0B0.c ⟨⟨false, 2431465117300570124⟩, ⟨false, 2431465117300570124⟩⟩ ⟨⟨false, 1999495295132446046⟩, ⟨false, 1999495295132446046⟩⟩ ⟨⟨false, 14338227608800598⟩, ⟨false, 14338227608800598⟩⟩ ⟨⟨false, 128572356858439129⟩, ⟨false, 128572356858439129⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S01G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S01G0B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨3697, 3200⟩ ⟨1857, 1600⟩ ⟨3, 1⟩ supCol3N15To19S01G0B0.c ⟨⟨false, 2431465117300570124⟩, ⟨false, 2431465117300570124⟩⟩ ⟨⟨false, 1999495295132446046⟩, ⟨false, 1999495295132446046⟩⟩ ⟨⟨false, 14338227608800598⟩, ⟨false, 14338227608800598⟩⟩ ⟨⟨false, 128572356858439129⟩, ⟨false, 128572356858439129⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S01G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S01G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨3697, 3200⟩ ⟨1857, 1600⟩ ⟨3, 1⟩ supCol3N15To19S01G0B0.c ⟨⟨false, 2431465117300570124⟩, ⟨false, 2431465117300570124⟩⟩ ⟨⟨false, 1999495295132446046⟩, ⟨false, 1999495295132446046⟩⟩ ⟨⟨false, 14338227608800598⟩, ⟨false, 14338227608800598⟩⟩ ⟨⟨false, 128572356858439129⟩, ⟨false, 128572356858439129⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S01G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨3697, 3200⟩ ⟨1857, 1600⟩ ⟨3, 1⟩ supCol3N15To19S01G0B0.c ⟨⟨false, 2431465117300570124⟩, ⟨false, 2431465117300570124⟩⟩ ⟨⟨false, 1999495295132446046⟩, ⟨false, 1999495295132446046⟩⟩ ⟨⟨false, 14338227608800598⟩, ⟨false, 14338227608800598⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S01G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S01G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨3697, 3200⟩ ⟨1857, 1600⟩ ⟨3, 1⟩ supCol3N15To19S01G0B0.c ⟨⟨false, 2431465117300570124⟩, ⟨false, 2431465117300570124⟩⟩ ⟨⟨false, 1999495295132446046⟩, ⟨false, 1999495295132446046⟩⟩ ⟨⟨false, 14338227608800598⟩, ⟨false, 14338227608800598⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S01G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S01G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨3697, 3200⟩ ⟨1857, 1600⟩ ⟨3, 1⟩ supCol3N15To19S01G0B0.c ⟨⟨false, 2431465117300570124⟩, ⟨false, 2431465117300570124⟩⟩ ⟨⟨false, 1999495295132446046⟩, ⟨false, 1999495295132446046⟩⟩ ⟨⟨false, 14338227608800598⟩, ⟨false, 14338227608800598⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S01G0B0.highPanels))) = []))))))
    supCol3N15To19S01G0B0_fin

private theorem supCol3N15To19S01G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨3697, 3200⟩ ⟨1857, 1600⟩ ⟨3, 1⟩ ⟨948334809, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2431465117300570124⟩ supCol3N15To19S01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N15To19S01G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N15To19S01G0B0] at hsc
  cases hsc with
  | head => exact supCol3N15To19S01G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N15To19Strip01_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip01 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N15To19Strip01_head supCol3N15To19Strip01_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N15To19S01G0] at hgrp
  cases hgrp with
  | head => exact supCol3N15To19S01G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N15To19Strip02_dbase :
    computeStripDBaseHi supCol3N15To19Strip02.rhoLo supCol3N15To19Strip02.rhoHi supCol3N15To19Strip02.R
      supCol3N15To19Strip02.bRhoHiHi supCol3N15To19Strip02.bRhoLoHi supCol3N15To19Strip02.sRhoLo = some ⟨false, 2439924273012253242⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19Strip02_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip02 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S02G0_head :
    checkSupportHGroupHeader ⟨937, 800⟩ supCol3N15To19S02G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S02G0B0_bds :
    computeSubcellBounds ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ ⟨945046957, 1000000000⟩ ⟨false, 2439924273012253242⟩
      ⟨42689, 50000⟩ ⟨1, 1⟩ supCol3N15To19S02G0B0 =
      some (⟨⟨false, 2439924273012253242⟩, ⟨false, 2439924273012253242⟩⟩, ⟨⟨false, 2055494339641921470⟩, ⟨false, 2055494339641921470⟩⟩, ⟨⟨false, 15331063749559448⟩, ⟨false, 15331063749559448⟩⟩, ⟨⟨false, 132949287645197889⟩, ⟨false, 132949287645197889⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S02G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ supCol3N15To19S02G0B0.c
      ⟨⟨false, 2439924273012253242⟩, ⟨false, 2439924273012253242⟩⟩ ⟨⟨false, 2055494339641921470⟩, ⟨false, 2055494339641921470⟩⟩ ⟨⟨false, 15331063749559448⟩, ⟨false, 15331063749559448⟩⟩ ⟨⟨false, 132949287645197889⟩, ⟨false, 132949287645197889⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S02G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1469, 12800⟩, [(⟨false, 5331800794407644⟩, ⟨false, 96449596395156494⟩), (⟨false, 5514102633339225⟩, ⟨false, 95043049934642265⟩), (⟨false, 5681808340384503⟩, ⟨false, 93678514148824469⟩), (⟨false, 5835860342483249⟩, ⟨false, 92354491853574944⟩), (⟨false, 5977139683972043⟩, ⟨false, 91069384058713804⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S02G0B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ supCol3N15To19S02G0B0.c
      ⟨⟨false, 2439924273012253242⟩, ⟨false, 2439924273012253242⟩⟩ ⟨⟨false, 2055494339641921470⟩, ⟨false, 2055494339641921470⟩⟩ ⟨⟨false, 15331063749559448⟩, ⟨false, 15331063749559448⟩⟩ ⟨⟨false, 132949287645197889⟩, ⟨false, 132949287645197889⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S02G0B0.lowPanels =
      [some ⟨⟨1469, 12800⟩, ⟨1349, 5120⟩, [(⟨false, 9667981665422761⟩, ⟨false, 20309673905519637⟩), (⟨false, 9031827491135826⟩, ⟨false, 18286100662075707⟩), (⟨false, 8435353970048655⟩, ⟨false, 16498185009960333⟩), (⟨false, 7878081172133421⟩, ⟨false, 14913755003232398⟩), (⟨false, 7358717099605098⟩, ⟨false, 13505690773956491⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S02G0B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ supCol3N15To19S02G0B0.c
      ⟨⟨false, 2439924273012253242⟩, ⟨false, 2439924273012253242⟩⟩ ⟨⟨false, 2055494339641921470⟩, ⟨false, 2055494339641921470⟩⟩ ⟨⟨false, 15331063749559448⟩, ⟨false, 15331063749559448⟩⟩ ⟨⟨false, 132949287645197889⟩, ⟨false, 132949287645197889⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N15To19S02G0B0.lowPanels =
      [some ⟨⟨1349, 5120⟩, ⟨7, 25⟩, [(⟨false, 225392475923982⟩, ⟨false, 119199045971651⟩), (⟨false, 173548161205089⟩, ⟨false, 86718344102629⟩), (⟨false, 133172766440568⟩, ⟨false, 63106746934701⟩), (⟨false, 101889439253960⟩, ⟨false, 45937991853985⟩), (⟨false, 77755887007590⟩, ⟨false, 33450638417527⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S02G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ supCol3N15To19S02G0B0.c
      ⟨⟨false, 2439924273012253242⟩, ⟨false, 2439924273012253242⟩⟩ ⟨⟨false, 2055494339641921470⟩, ⟨false, 2055494339641921470⟩⟩ ⟨⟨false, 15331063749559448⟩, ⟨false, 15331063749559448⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S02G0B0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨41, 64⟩, [⟨false, 183663107422242⟩, ⟨false, 123989130170054⟩, ⟨false, 84070235834069⟩, ⟨false, 57172375605613⟩, ⟨false, 38982723202223⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S02G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ supCol3N15To19S02G0B0.c
      ⟨⟨false, 2439924273012253242⟩, ⟨false, 2439924273012253242⟩⟩ ⟨⟨false, 2055494339641921470⟩, ⟨false, 2055494339641921470⟩⟩ ⟨⟨false, 15331063749559448⟩, ⟨false, 15331063749559448⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S02G0B0.highPanels =
      [some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 7949234240383822⟩, ⟨false, 7443661434840417⟩, ⟨false, 6997094547681058⟩, ⟨false, 6600157581539362⟩, ⟨false, 6245397716956175⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S02G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ ⟨945046957, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨42689, 50000⟩ ⟨1, 1⟩ supCol3N15To19S02G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1469, 12800⟩, [(⟨false, 5331800794407644⟩, ⟨false, 96449596395156494⟩), (⟨false, 5514102633339225⟩, ⟨false, 95043049934642265⟩), (⟨false, 5681808340384503⟩, ⟨false, 93678514148824469⟩), (⟨false, 5835860342483249⟩, ⟨false, 92354491853574944⟩), (⟨false, 5977139683972043⟩, ⟨false, 91069384058713804⟩)]⟩,
      some ⟨⟨1469, 12800⟩, ⟨1349, 5120⟩, [(⟨false, 9667981665422761⟩, ⟨false, 20309673905519637⟩), (⟨false, 9031827491135826⟩, ⟨false, 18286100662075707⟩), (⟨false, 8435353970048655⟩, ⟨false, 16498185009960333⟩), (⟨false, 7878081172133421⟩, ⟨false, 14913755003232398⟩), (⟨false, 7358717099605098⟩, ⟨false, 13505690773956491⟩)]⟩,
      some ⟨⟨1349, 5120⟩, ⟨7, 25⟩, [(⟨false, 225392475923982⟩, ⟨false, 119199045971651⟩), (⟨false, 173548161205089⟩, ⟨false, 86718344102629⟩), (⟨false, 133172766440568⟩, ⟨false, 63106746934701⟩), (⟨false, 101889439253960⟩, ⟨false, 45937991853985⟩), (⟨false, 77755887007590⟩, ⟨false, 33450638417527⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨41, 64⟩, [⟨false, 183663107422242⟩, ⟨false, 123989130170054⟩, ⟨false, 84070235834069⟩, ⟨false, 57172375605613⟩, ⟨false, 38982723202223⟩]⟩,
      some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 7949234240383822⟩, ⟨false, 7443661434840417⟩, ⟨false, 6997094547681058⟩, ⟨false, 6600157581539362⟩, ⟨false, 6245397716956175⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S02G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ ⟨945046957, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2439924273012253242⟩ ⟨42689, 50000⟩ ⟨1, 1⟩ supCol3N15To19S02G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N15To19S02G0B0_bds supCol3N15To19_a0_eq supCol3N15To19_endN_eq supCol3N15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ supCol3N15To19S02G0B0.c ⟨⟨false, 2439924273012253242⟩, ⟨false, 2439924273012253242⟩⟩ ⟨⟨false, 2055494339641921470⟩, ⟨false, 2055494339641921470⟩⟩ ⟨⟨false, 15331063749559448⟩, ⟨false, 15331063749559448⟩⟩ ⟨⟨false, 132949287645197889⟩, ⟨false, 132949287645197889⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S02G0B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ supCol3N15To19S02G0B0.c ⟨⟨false, 2439924273012253242⟩, ⟨false, 2439924273012253242⟩⟩ ⟨⟨false, 2055494339641921470⟩, ⟨false, 2055494339641921470⟩⟩ ⟨⟨false, 15331063749559448⟩, ⟨false, 15331063749559448⟩⟩ ⟨⟨false, 132949287645197889⟩, ⟨false, 132949287645197889⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S02G0B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ supCol3N15To19S02G0B0.c ⟨⟨false, 2439924273012253242⟩, ⟨false, 2439924273012253242⟩⟩ ⟨⟨false, 2055494339641921470⟩, ⟨false, 2055494339641921470⟩⟩ ⟨⟨false, 15331063749559448⟩, ⟨false, 15331063749559448⟩⟩ ⟨⟨false, 132949287645197889⟩, ⟨false, 132949287645197889⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N15To19S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S02G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ supCol3N15To19S02G0B0.c ⟨⟨false, 2439924273012253242⟩, ⟨false, 2439924273012253242⟩⟩ ⟨⟨false, 2055494339641921470⟩, ⟨false, 2055494339641921470⟩⟩ ⟨⟨false, 15331063749559448⟩, ⟨false, 15331063749559448⟩⟩ ⟨⟨false, 132949287645197889⟩, ⟨false, 132949287645197889⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N15To19S02G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ supCol3N15To19S02G0B0.c ⟨⟨false, 2439924273012253242⟩, ⟨false, 2439924273012253242⟩⟩ ⟨⟨false, 2055494339641921470⟩, ⟨false, 2055494339641921470⟩⟩ ⟨⟨false, 15331063749559448⟩, ⟨false, 15331063749559448⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S02G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S02G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ supCol3N15To19S02G0B0.c ⟨⟨false, 2439924273012253242⟩, ⟨false, 2439924273012253242⟩⟩ ⟨⟨false, 2055494339641921470⟩, ⟨false, 2055494339641921470⟩⟩ ⟨⟨false, 15331063749559448⟩, ⟨false, 15331063749559448⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S02G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S02G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ supCol3N15To19S02G0B0.c ⟨⟨false, 2439924273012253242⟩, ⟨false, 2439924273012253242⟩⟩ ⟨⟨false, 2055494339641921470⟩, ⟨false, 2055494339641921470⟩⟩ ⟨⟨false, 15331063749559448⟩, ⟨false, 15331063749559448⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S02G0B0.highPanels))) = []))))))
    supCol3N15To19S02G0B0_fin

private theorem supCol3N15To19S02G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨1857, 1600⟩ ⟨937, 800⟩ ⟨3, 1⟩ ⟨945046957, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2439924273012253242⟩ supCol3N15To19S02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N15To19S02G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N15To19S02G0B0] at hsc
  cases hsc with
  | head => exact supCol3N15To19S02G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N15To19Strip02_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip02 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N15To19Strip02_head supCol3N15To19Strip02_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N15To19S02G0] at hgrp
  cases hgrp with
  | head => exact supCol3N15To19S02G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N15To19Strip03_dbase :
    computeStripDBaseHi supCol3N15To19Strip03.rhoLo supCol3N15To19Strip03.rhoHi supCol3N15To19Strip03.R
      supCol3N15To19Strip03.bRhoHiHi supCol3N15To19Strip03.bRhoLoHi supCol3N15To19Strip03.sRhoLo = some ⟨false, 2448401573402575863⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19Strip03_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip03 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S03G0_head :
    checkSupportHGroupHeader ⟨1891, 1600⟩ supCol3N15To19S03G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S03G0B0_bds :
    computeSubcellBounds ⟨937, 800⟩ ⟨1891, 1600⟩ ⟨3, 1⟩ ⟨941774843, 1000000000⟩ ⟨false, 2448401573402575863⟩
      ⟨84611, 100000⟩ ⟨1, 1⟩ supCol3N15To19S03G0B0 =
      some (⟨⟨false, 2448401573402575863⟩, ⟨false, 2448401573402575863⟩⟩, ⟨⟨false, 2111493384151396894⟩, ⟨false, 2111493384151396894⟩⟩, ⟨⟨false, 16329488941560802⟩, ⟨false, 16329488941560802⟩⟩, ⟨⟨false, 137210127031371664⟩, ⟨false, 137210127031371664⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S03G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨937, 800⟩ ⟨1891, 1600⟩ ⟨3, 1⟩ supCol3N15To19S03G0B0.c
      ⟨⟨false, 2448401573402575863⟩, ⟨false, 2448401573402575863⟩⟩ ⟨⟨false, 2111493384151396894⟩, ⟨false, 2111493384151396894⟩⟩ ⟨⟨false, 16329488941560802⟩, ⟨false, 16329488941560802⟩⟩ ⟨⟨false, 137210127031371664⟩, ⟨false, 137210127031371664⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S03G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4207, 25600⟩, [(⟨false, 10640710913100470⟩, ⟨false, 110762796832095113⟩), (⟨false, 10731856355299055⟩, ⟨false, 108250409938812997⟩), (⟨false, 10792686802279340⟩, ⟨false, 105869554857622709⟩), (⟨false, 10827380656789924⟩, ⟨false, 103611144527967278⟩), (⟨false, 10839647966445234⟩, ⟨false, 101466813523360176⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S03G0B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨937, 800⟩ ⟨1891, 1600⟩ ⟨3, 1⟩ supCol3N15To19S03G0B0.c
      ⟨⟨false, 2448401573402575863⟩, ⟨false, 2448401573402575863⟩⟩ ⟨⟨false, 2111493384151396894⟩, ⟨false, 2111493384151396894⟩⟩ ⟨⟨false, 16329488941560802⟩, ⟨false, 16329488941560802⟩⟩ ⟨⟨false, 137210127031371664⟩, ⟨false, 137210127031371664⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S03G0B0.lowPanels =
      [some ⟨⟨4207, 25600⟩, ⟨7, 25⟩, [(⟨false, 5333248966870973⟩, ⟨false, 6156185627533105⟩), (⟨false, 4723745853330819⟩, ⟨false, 5209429972902589⟩), (⟨false, 4180596591055626⟩, ⟨false, 4417571607473014⟩), (⟨false, 3698060178511421⟩, ⟨false, 3753524432932578⟩), (⟨false, 3270319917729077⟩, ⟨false, 3195268842833649⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S03G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨937, 800⟩ ⟨1891, 1600⟩ ⟨3, 1⟩ supCol3N15To19S03G0B0.c
      ⟨⟨false, 2448401573402575863⟩, ⟨false, 2448401573402575863⟩⟩ ⟨⟨false, 2111493384151396894⟩, ⟨false, 2111493384151396894⟩⟩ ⟨⟨false, 16329488941560802⟩, ⟨false, 16329488941560802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S03G0B0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨327, 512⟩, [⟨false, 196317175206483⟩, ⟨false, 132568515849351⟩, ⟨false, 89899545663462⟩, ⟨false, 61115525847666⟩, ⟨false, 41611400733927⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S03G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨937, 800⟩ ⟨1891, 1600⟩ ⟨3, 1⟩ supCol3N15To19S03G0B0.c
      ⟨⟨false, 2448401573402575863⟩, ⟨false, 2448401573402575863⟩⟩ ⟨⟨false, 2111493384151396894⟩, ⟨false, 2111493384151396894⟩⟩ ⟨⟨false, 16329488941560802⟩, ⟨false, 16329488941560802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S03G0B0.highPanels =
      [some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 8412574875550785⟩, ⟨false, 7893934194739990⟩, ⟨false, 7435678758541130⟩, ⟨false, 7027953850413554⟩, ⟨false, 6663685387530109⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S03G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨937, 800⟩ ⟨1891, 1600⟩ ⟨3, 1⟩ ⟨941774843, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨84611, 100000⟩ ⟨1, 1⟩ supCol3N15To19S03G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4207, 25600⟩, [(⟨false, 10640710913100470⟩, ⟨false, 110762796832095113⟩), (⟨false, 10731856355299055⟩, ⟨false, 108250409938812997⟩), (⟨false, 10792686802279340⟩, ⟨false, 105869554857622709⟩), (⟨false, 10827380656789924⟩, ⟨false, 103611144527967278⟩), (⟨false, 10839647966445234⟩, ⟨false, 101466813523360176⟩)]⟩,
      some ⟨⟨4207, 25600⟩, ⟨7, 25⟩, [(⟨false, 5333248966870973⟩, ⟨false, 6156185627533105⟩), (⟨false, 4723745853330819⟩, ⟨false, 5209429972902589⟩), (⟨false, 4180596591055626⟩, ⟨false, 4417571607473014⟩), (⟨false, 3698060178511421⟩, ⟨false, 3753524432932578⟩), (⟨false, 3270319917729077⟩, ⟨false, 3195268842833649⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨327, 512⟩, [⟨false, 196317175206483⟩, ⟨false, 132568515849351⟩, ⟨false, 89899545663462⟩, ⟨false, 61115525847666⟩, ⟨false, 41611400733927⟩]⟩,
      some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 8412574875550785⟩, ⟨false, 7893934194739990⟩, ⟨false, 7435678758541130⟩, ⟨false, 7027953850413554⟩, ⟨false, 6663685387530109⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S03G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨937, 800⟩ ⟨1891, 1600⟩ ⟨3, 1⟩ ⟨941774843, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2448401573402575863⟩ ⟨84611, 100000⟩ ⟨1, 1⟩ supCol3N15To19S03G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N15To19S03G0B0_bds supCol3N15To19_a0_eq supCol3N15To19_endN_eq supCol3N15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨937, 800⟩ ⟨1891, 1600⟩ ⟨3, 1⟩ supCol3N15To19S03G0B0.c ⟨⟨false, 2448401573402575863⟩, ⟨false, 2448401573402575863⟩⟩ ⟨⟨false, 2111493384151396894⟩, ⟨false, 2111493384151396894⟩⟩ ⟨⟨false, 16329488941560802⟩, ⟨false, 16329488941560802⟩⟩ ⟨⟨false, 137210127031371664⟩, ⟨false, 137210127031371664⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S03G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S03G0B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨937, 800⟩ ⟨1891, 1600⟩ ⟨3, 1⟩ supCol3N15To19S03G0B0.c ⟨⟨false, 2448401573402575863⟩, ⟨false, 2448401573402575863⟩⟩ ⟨⟨false, 2111493384151396894⟩, ⟨false, 2111493384151396894⟩⟩ ⟨⟨false, 16329488941560802⟩, ⟨false, 16329488941560802⟩⟩ ⟨⟨false, 137210127031371664⟩, ⟨false, 137210127031371664⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S03G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S03G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨937, 800⟩ ⟨1891, 1600⟩ ⟨3, 1⟩ supCol3N15To19S03G0B0.c ⟨⟨false, 2448401573402575863⟩, ⟨false, 2448401573402575863⟩⟩ ⟨⟨false, 2111493384151396894⟩, ⟨false, 2111493384151396894⟩⟩ ⟨⟨false, 16329488941560802⟩, ⟨false, 16329488941560802⟩⟩ ⟨⟨false, 137210127031371664⟩, ⟨false, 137210127031371664⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S03G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨937, 800⟩ ⟨1891, 1600⟩ ⟨3, 1⟩ supCol3N15To19S03G0B0.c ⟨⟨false, 2448401573402575863⟩, ⟨false, 2448401573402575863⟩⟩ ⟨⟨false, 2111493384151396894⟩, ⟨false, 2111493384151396894⟩⟩ ⟨⟨false, 16329488941560802⟩, ⟨false, 16329488941560802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S03G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S03G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨937, 800⟩ ⟨1891, 1600⟩ ⟨3, 1⟩ supCol3N15To19S03G0B0.c ⟨⟨false, 2448401573402575863⟩, ⟨false, 2448401573402575863⟩⟩ ⟨⟨false, 2111493384151396894⟩, ⟨false, 2111493384151396894⟩⟩ ⟨⟨false, 16329488941560802⟩, ⟨false, 16329488941560802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S03G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S03G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨937, 800⟩ ⟨1891, 1600⟩ ⟨3, 1⟩ supCol3N15To19S03G0B0.c ⟨⟨false, 2448401573402575863⟩, ⟨false, 2448401573402575863⟩⟩ ⟨⟨false, 2111493384151396894⟩, ⟨false, 2111493384151396894⟩⟩ ⟨⟨false, 16329488941560802⟩, ⟨false, 16329488941560802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S03G0B0.highPanels))) = []))))))
    supCol3N15To19S03G0B0_fin

private theorem supCol3N15To19S03G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨937, 800⟩ ⟨1891, 1600⟩ ⟨3, 1⟩ ⟨941774843, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2448401573402575863⟩ supCol3N15To19S03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N15To19S03G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N15To19S03G0B0] at hsc
  cases hsc with
  | head => exact supCol3N15To19S03G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N15To19Strip03_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip03 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N15To19Strip03_head supCol3N15To19Strip03_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N15To19S03G0] at hgrp
  cases hgrp with
  | head => exact supCol3N15To19S03G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N15To19Strip04_dbase :
    computeStripDBaseHi supCol3N15To19Strip04.rhoLo supCol3N15To19Strip04.rhoHi supCol3N15To19Strip04.R
      supCol3N15To19Strip04.bRhoHiHi supCol3N15To19Strip04.bRhoLoHi supCol3N15To19Strip04.sRhoLo = some ⟨false, 2456896948143326205⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19Strip04_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip04 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S04G0_head :
    checkSupportHGroupHeader ⟨477, 400⟩ supCol3N15To19S04G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S04G0B0_bds :
    computeSubcellBounds ⟨1891, 1600⟩ ⟨477, 400⟩ ⟨3, 1⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨83857, 100000⟩ ⟨1, 1⟩ supCol3N15To19S04G0B0 =
      some (⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩, ⟨⟨false, 2167492428660872318⟩, ⟨false, 2167492428660872318⟩⟩, ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩, ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S04G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨1891, 1600⟩ ⟨477, 400⟩ ⟨3, 1⟩ supCol3N15To19S04G0B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2167492428660872318⟩, ⟨false, 2167492428660872318⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S04G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5053, 25600⟩, [(⟨false, 13600090501762092⟩, ⟨false, 115426950978693075⟩), (⟨false, 13513593656502943⟩, ⟨false, 112413515180578624⟩), (⟨false, 13401656110844747⟩, ⟨false, 109595245921474724⟩), (⟨false, 13270363215337523⟩, ⟨false, 106954743574913831⟩), (⟨false, 13124665754939899⟩, ⟨false, 104476431632560544⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S04G0B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨1891, 1600⟩ ⟨477, 400⟩ ⟨3, 1⟩ supCol3N15To19S04G0B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2167492428660872318⟩, ⟨false, 2167492428660872318⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S04G0B0.lowPanels =
      [some ⟨⟨5053, 25600⟩, ⟨7, 25⟩, [(⟨false, 2983767750459383⟩, ⟨false, 2453788605504746⟩), (⟨false, 2546662713948952⟩, ⟨false, 1985151997455994⟩), (⟨false, 2169811056593553⟩, ⟨false, 1608635033382832⟩), (⟨false, 1846167004611668⟩, ⟨false, 1305566163779561⟩), (⟨false, 1569066937850595⟩, ⟨false, 1061180029967174⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S04G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨1891, 1600⟩ ⟨477, 400⟩ ⟨3, 1⟩ supCol3N15To19S04G0B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2167492428660872318⟩, ⟨false, 2167492428660872318⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S04G0B0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨165, 256⟩, [⟨false, 345204884395765⟩, ⟨false, 253144079650890⟩, ⟨false, 187332636345288⟩, ⟨false, 139649043522988⟩, ⟨false, 104670888802078⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S04G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨1891, 1600⟩ ⟨477, 400⟩ ⟨3, 1⟩ supCol3N15To19S04G0B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2167492428660872318⟩, ⟨false, 2167492428660872318⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S04G0B0.highPanels =
      [some ⟨⟨165, 256⟩, ⟨1023, 1024⟩, [⟨false, 7997272554820775⟩, ⟨false, 7489082728534615⟩, ⟨false, 7040162290372746⟩, ⟨false, 6640889569161804⟩, ⟨false, 6284060660136078⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S04G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨1891, 1600⟩ ⟨477, 400⟩ ⟨3, 1⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨83857, 100000⟩ ⟨1, 1⟩ supCol3N15To19S04G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5053, 25600⟩, [(⟨false, 13600090501762092⟩, ⟨false, 115426950978693075⟩), (⟨false, 13513593656502943⟩, ⟨false, 112413515180578624⟩), (⟨false, 13401656110844747⟩, ⟨false, 109595245921474724⟩), (⟨false, 13270363215337523⟩, ⟨false, 106954743574913831⟩), (⟨false, 13124665754939899⟩, ⟨false, 104476431632560544⟩)]⟩,
      some ⟨⟨5053, 25600⟩, ⟨7, 25⟩, [(⟨false, 2983767750459383⟩, ⟨false, 2453788605504746⟩), (⟨false, 2546662713948952⟩, ⟨false, 1985151997455994⟩), (⟨false, 2169811056593553⟩, ⟨false, 1608635033382832⟩), (⟨false, 1846167004611668⟩, ⟨false, 1305566163779561⟩), (⟨false, 1569066937850595⟩, ⟨false, 1061180029967174⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨165, 256⟩, [⟨false, 345204884395765⟩, ⟨false, 253144079650890⟩, ⟨false, 187332636345288⟩, ⟨false, 139649043522988⟩, ⟨false, 104670888802078⟩]⟩,
      some ⟨⟨165, 256⟩, ⟨1023, 1024⟩, [⟨false, 7997272554820775⟩, ⟨false, 7489082728534615⟩, ⟨false, 7040162290372746⟩, ⟨false, 6640889569161804⟩, ⟨false, 6284060660136078⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S04G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨1891, 1600⟩ ⟨477, 400⟩ ⟨3, 1⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨83857, 100000⟩ ⟨1, 1⟩ supCol3N15To19S04G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N15To19S04G0B0_bds supCol3N15To19_a0_eq supCol3N15To19_endN_eq supCol3N15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨1891, 1600⟩ ⟨477, 400⟩ ⟨3, 1⟩ supCol3N15To19S04G0B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2167492428660872318⟩, ⟨false, 2167492428660872318⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S04G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S04G0B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨1891, 1600⟩ ⟨477, 400⟩ ⟨3, 1⟩ supCol3N15To19S04G0B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2167492428660872318⟩, ⟨false, 2167492428660872318⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S04G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S04G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨1891, 1600⟩ ⟨477, 400⟩ ⟨3, 1⟩ supCol3N15To19S04G0B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2167492428660872318⟩, ⟨false, 2167492428660872318⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S04G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨1891, 1600⟩ ⟨477, 400⟩ ⟨3, 1⟩ supCol3N15To19S04G0B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2167492428660872318⟩, ⟨false, 2167492428660872318⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S04G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S04G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨1891, 1600⟩ ⟨477, 400⟩ ⟨3, 1⟩ supCol3N15To19S04G0B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2167492428660872318⟩, ⟨false, 2167492428660872318⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S04G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S04G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨1891, 1600⟩ ⟨477, 400⟩ ⟨3, 1⟩ supCol3N15To19S04G0B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2167492428660872318⟩, ⟨false, 2167492428660872318⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S04G0B0.highPanels))) = []))))))
    supCol3N15To19S04G0B0_fin

private theorem supCol3N15To19S04G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨1891, 1600⟩ ⟨477, 400⟩ ⟨3, 1⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ supCol3N15To19S04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N15To19S04G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N15To19S04G0B0] at hsc
  cases hsc with
  | head => exact supCol3N15To19S04G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N15To19Strip04_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip04 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N15To19Strip04_head supCol3N15To19Strip04_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N15To19S04G0] at hgrp
  cases hgrp with
  | head => exact supCol3N15To19S04G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N15To19Strip05_dbase :
    computeStripDBaseHi supCol3N15To19Strip05.rhoLo supCol3N15To19Strip05.rhoHi supCol3N15To19Strip05.R
      supCol3N15To19Strip05.bRhoHiHi supCol3N15To19Strip05.bRhoLoHi supCol3N15To19Strip05.sRhoLo = some ⟨false, 2473941628986969389⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19Strip05_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip05 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S05G0_head :
    checkSupportHGroupHeader ⟨971, 800⟩ supCol3N15To19S05G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S05G0B0_bds :
    computeSubcellBounds ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ ⟨93205231, 100000000⟩ ⟨false, 2473941628986969389⟩
      ⟨82389, 100000⟩ ⟨1, 1⟩ supCol3N15To19S05G0B0 =
      some (⟨⟨false, 2473941628986969389⟩, ⟨false, 2473941628986969389⟩⟩, ⟨⟨false, 2279490517679823171⟩, ⟨false, 2279490517679823171⟩⟩, ⟨⟨false, 19358434493213639⟩, ⟨false, 19358434493213639⟩⟩, ⟨⟨false, 149394629832363633⟩, ⟨false, 149394629832363633⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S05G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ supCol3N15To19S05G0B0.c
      ⟨⟨false, 2473941628986969389⟩, ⟨false, 2473941628986969389⟩⟩ ⟨⟨false, 2279490517679823171⟩, ⟨false, 2279490517679823171⟩⟩ ⟨⟨false, 19358434493213639⟩, ⟨false, 19358434493213639⟩⟩ ⟨⟨false, 149394629832363633⟩, ⟨false, 149394629832363633⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S05G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1469, 12800⟩, [(⟨false, 5543658821224128⟩, ⟨false, 97899333763789971⟩), (⟨false, 5743931226258699⟩, ⟨false, 96544460738574880⟩), (⟨false, 5929503529860773⟩, ⟨false, 95227677357695868⟩), (⟨false, 6101240601128537⟩, ⟨false, 93947654768236273⟩), (⟨false, 6259969436053074⟩, ⟨false, 92703221610236560⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S05G0B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ supCol3N15To19S05G0B0.c
      ⟨⟨false, 2473941628986969389⟩, ⟨false, 2473941628986969389⟩⟩ ⟨⟨false, 2279490517679823171⟩, ⟨false, 2279490517679823171⟩⟩ ⟨⟨false, 19358434493213639⟩, ⟨false, 19358434493213639⟩⟩ ⟨⟨false, 149394629832363633⟩, ⟨false, 149394629832363633⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S05G0B0.lowPanels =
      [some ⟨⟨1469, 12800⟩, ⟨3161, 12800⟩, [(⟨false, 10546087460318590⟩, ⟨false, 22322397490066413⟩), (⟨false, 9968187989151821⟩, ⟨false, 20234327106211637⟩), (⟨false, 9409918938759832⟩, ⟨false, 18372232454352048⟩), (⟨false, 8874623477933057⟩, ⟨false, 16707906061738472⟩), (⟨false, 8364226955130327⟩, ⟨false, 15217117849324825⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S05G0B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ supCol3N15To19S05G0B0.c
      ⟨⟨false, 2473941628986969389⟩, ⟨false, 2473941628986969389⟩⟩ ⟨⟨false, 2279490517679823171⟩, ⟨false, 2279490517679823171⟩⟩ ⟨⟨false, 19358434493213639⟩, ⟨false, 19358434493213639⟩⟩ ⟨⟨false, 149394629832363633⟩, ⟨false, 149394629832363633⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N15To19S05G0B0.lowPanels =
      [some ⟨⟨3161, 12800⟩, ⟨7, 25⟩, [(⟨false, 765475203925240⟩, ⟨false, 446573211776829⟩), (⟨false, 616572758327065⟩, ⟨false, 339237783233422⟩), (⟨false, 495016280196017⟩, ⟨false, 257830343232102⟩), (⟨false, 396310367472034⟩, ⟨false, 196057698536734⟩), (⟨false, 316518745396063⟩, ⟨false, 149161106394710⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S05G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ supCol3N15To19S05G0B0.c
      ⟨⟨false, 2473941628986969389⟩, ⟨false, 2473941628986969389⟩⟩ ⟨⟨false, 2279490517679823171⟩, ⟨false, 2279490517679823171⟩⟩ ⟨⟨false, 19358434493213639⟩, ⟨false, 19358434493213639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S05G0B0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨167, 256⟩, [⟨false, 272751753803147⟩, ⟨false, 186250124753761⟩, ⟨false, 127747262114958⟩, ⟨false, 87980374230643⟩, ⟨false, 60791622490838⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S05G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ supCol3N15To19S05G0B0.c
      ⟨⟨false, 2473941628986969389⟩, ⟨false, 2473941628986969389⟩⟩ ⟨⟨false, 2279490517679823171⟩, ⟨false, 2279490517679823171⟩⟩ ⟨⟨false, 19358434493213639⟩, ⟨false, 19358434493213639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S05G0B0.highPanels =
      [some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 6204283628487260⟩, ⟨false, 5745166857136816⟩, ⟨false, 5342131305768674⟩, ⟨false, 4986325828594921⟩, ⟨false, 4669775909789916⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S05G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ ⟨93205231, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨82389, 100000⟩ ⟨1, 1⟩ supCol3N15To19S05G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1469, 12800⟩, [(⟨false, 5543658821224128⟩, ⟨false, 97899333763789971⟩), (⟨false, 5743931226258699⟩, ⟨false, 96544460738574880⟩), (⟨false, 5929503529860773⟩, ⟨false, 95227677357695868⟩), (⟨false, 6101240601128537⟩, ⟨false, 93947654768236273⟩), (⟨false, 6259969436053074⟩, ⟨false, 92703221610236560⟩)]⟩,
      some ⟨⟨1469, 12800⟩, ⟨3161, 12800⟩, [(⟨false, 10546087460318590⟩, ⟨false, 22322397490066413⟩), (⟨false, 9968187989151821⟩, ⟨false, 20234327106211637⟩), (⟨false, 9409918938759832⟩, ⟨false, 18372232454352048⟩), (⟨false, 8874623477933057⟩, ⟨false, 16707906061738472⟩), (⟨false, 8364226955130327⟩, ⟨false, 15217117849324825⟩)]⟩,
      some ⟨⟨3161, 12800⟩, ⟨7, 25⟩, [(⟨false, 765475203925240⟩, ⟨false, 446573211776829⟩), (⟨false, 616572758327065⟩, ⟨false, 339237783233422⟩), (⟨false, 495016280196017⟩, ⟨false, 257830343232102⟩), (⟨false, 396310367472034⟩, ⟨false, 196057698536734⟩), (⟨false, 316518745396063⟩, ⟨false, 149161106394710⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨167, 256⟩, [⟨false, 272751753803147⟩, ⟨false, 186250124753761⟩, ⟨false, 127747262114958⟩, ⟨false, 87980374230643⟩, ⟨false, 60791622490838⟩]⟩,
      some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 6204283628487260⟩, ⟨false, 5745166857136816⟩, ⟨false, 5342131305768674⟩, ⟨false, 4986325828594921⟩, ⟨false, 4669775909789916⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S05G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ ⟨93205231, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2473941628986969389⟩ ⟨82389, 100000⟩ ⟨1, 1⟩ supCol3N15To19S05G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N15To19S05G0B0_bds supCol3N15To19_a0_eq supCol3N15To19_endN_eq supCol3N15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ supCol3N15To19S05G0B0.c ⟨⟨false, 2473941628986969389⟩, ⟨false, 2473941628986969389⟩⟩ ⟨⟨false, 2279490517679823171⟩, ⟨false, 2279490517679823171⟩⟩ ⟨⟨false, 19358434493213639⟩, ⟨false, 19358434493213639⟩⟩ ⟨⟨false, 149394629832363633⟩, ⟨false, 149394629832363633⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S05G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S05G0B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ supCol3N15To19S05G0B0.c ⟨⟨false, 2473941628986969389⟩, ⟨false, 2473941628986969389⟩⟩ ⟨⟨false, 2279490517679823171⟩, ⟨false, 2279490517679823171⟩⟩ ⟨⟨false, 19358434493213639⟩, ⟨false, 19358434493213639⟩⟩ ⟨⟨false, 149394629832363633⟩, ⟨false, 149394629832363633⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S05G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S05G0B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ supCol3N15To19S05G0B0.c ⟨⟨false, 2473941628986969389⟩, ⟨false, 2473941628986969389⟩⟩ ⟨⟨false, 2279490517679823171⟩, ⟨false, 2279490517679823171⟩⟩ ⟨⟨false, 19358434493213639⟩, ⟨false, 19358434493213639⟩⟩ ⟨⟨false, 149394629832363633⟩, ⟨false, 149394629832363633⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N15To19S05G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S05G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ supCol3N15To19S05G0B0.c ⟨⟨false, 2473941628986969389⟩, ⟨false, 2473941628986969389⟩⟩ ⟨⟨false, 2279490517679823171⟩, ⟨false, 2279490517679823171⟩⟩ ⟨⟨false, 19358434493213639⟩, ⟨false, 19358434493213639⟩⟩ ⟨⟨false, 149394629832363633⟩, ⟨false, 149394629832363633⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N15To19S05G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ supCol3N15To19S05G0B0.c ⟨⟨false, 2473941628986969389⟩, ⟨false, 2473941628986969389⟩⟩ ⟨⟨false, 2279490517679823171⟩, ⟨false, 2279490517679823171⟩⟩ ⟨⟨false, 19358434493213639⟩, ⟨false, 19358434493213639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S05G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S05G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ supCol3N15To19S05G0B0.c ⟨⟨false, 2473941628986969389⟩, ⟨false, 2473941628986969389⟩⟩ ⟨⟨false, 2279490517679823171⟩, ⟨false, 2279490517679823171⟩⟩ ⟨⟨false, 19358434493213639⟩, ⟨false, 19358434493213639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S05G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S05G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ supCol3N15To19S05G0B0.c ⟨⟨false, 2473941628986969389⟩, ⟨false, 2473941628986969389⟩⟩ ⟨⟨false, 2279490517679823171⟩, ⟨false, 2279490517679823171⟩⟩ ⟨⟨false, 19358434493213639⟩, ⟨false, 19358434493213639⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S05G0B0.highPanels))) = []))))))
    supCol3N15To19S05G0B0_fin

private theorem supCol3N15To19S05G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨477, 400⟩ ⟨971, 800⟩ ⟨3, 1⟩ ⟨93205231, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2473941628986969389⟩ supCol3N15To19S05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N15To19S05G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N15To19S05G0B0] at hsc
  cases hsc with
  | head => exact supCol3N15To19S05G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N15To19Strip05_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip05 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N15To19Strip05_head supCol3N15To19Strip05_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N15To19S05G0] at hgrp
  cases hgrp with
  | head => exact supCol3N15To19S05G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N15To19Strip06_dbase :
    computeStripDBaseHi supCol3N15To19Strip06.rhoLo supCol3N15To19Strip06.rhoHi supCol3N15To19Strip06.R
      supCol3N15To19Strip06.bRhoHiHi supCol3N15To19Strip06.bRhoLoHi supCol3N15To19Strip06.sRhoLo = some ⟨false, 2491057731011979957⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19Strip06_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip06 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S06G0_head :
    checkSupportHGroupHeader ⟨247, 200⟩ supCol3N15To19S06G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S06G0B0_bds :
    computeSubcellBounds ⟨971, 800⟩ ⟨247, 200⟩ ⟨3, 1⟩ ⟨462824081, 500000000⟩ ⟨false, 2491057731011979957⟩
      ⟨80971, 100000⟩ ⟨1, 1⟩ supCol3N15To19S06G0B0 =
      some (⟨⟨false, 2491057731011979957⟩, ⟨false, 2491057731011979957⟩⟩, ⟨⟨false, 2391488606698774019⟩, ⟨false, 2391488606698774019⟩⟩, ⟨⟨false, 21405924647111312⟩, ⟨false, 21405924647111312⟩⟩, ⟨⟨false, 157096629027004790⟩, ⟨false, 157096629027004790⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S06G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨971, 800⟩ ⟨247, 200⟩ ⟨3, 1⟩ supCol3N15To19S06G0B0.c
      ⟨⟨false, 2491057731011979957⟩, ⟨false, 2491057731011979957⟩⟩ ⟨⟨false, 2391488606698774019⟩, ⟨false, 2391488606698774019⟩⟩ ⟨⟨false, 21405924647111312⟩, ⟨false, 21405924647111312⟩⟩ ⟨⟨false, 157096629027004790⟩, ⟨false, 157096629027004790⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S06G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5053, 25600⟩, [(⟨false, 14657682974865458⟩, ⟨false, 117857762242027733⟩), (⟨false, 14599580215367769⟩, ⟨false, 114838749473779556⟩), (⟨false, 14510953058462058⟩, ⟨false, 112009661783956522⟩), (⟨false, 14398388525357804⟩, ⟨false, 109354174602957515⟩), (⟨false, 14267370626478813⟩, ⟨false, 106857589232718804⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S06G0B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨971, 800⟩ ⟨247, 200⟩ ⟨3, 1⟩ supCol3N15To19S06G0B0.c
      ⟨⟨false, 2491057731011979957⟩, ⟨false, 2491057731011979957⟩⟩ ⟨⟨false, 2391488606698774019⟩, ⟨false, 2391488606698774019⟩⟩ ⟨⟨false, 21405924647111312⟩, ⟨false, 21405924647111312⟩⟩ ⟨⟨false, 157096629027004790⟩, ⟨false, 157096629027004790⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S06G0B0.lowPanels =
      [some ⟨⟨5053, 25600⟩, ⟨7, 25⟩, [(⟨false, 3593939405029459⟩, ⟨false, 2885593996174281⟩), (⟨false, 3100154411432396⟩, ⟨false, 2356708545050663⟩), (⟨false, 2669061560849156⟩, ⟨false, 1927683777692652⟩), (⟨false, 2294346164069277⟩, ⟨false, 1579062394436224⟩), (⟨false, 1969766278209886⟩, ⟨false, 1295302376134531⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S06G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨971, 800⟩ ⟨247, 200⟩ ⟨3, 1⟩ supCol3N15To19S06G0B0.c
      ⟨⟨false, 2491057731011979957⟩, ⟨false, 2491057731011979957⟩⟩ ⟨⟨false, 2391488606698774019⟩, ⟨false, 2391488606698774019⟩⟩ ⟨⟨false, 21405924647111312⟩, ⟨false, 21405924647111312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S06G0B0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨167, 256⟩, [⟨false, 381918066482227⟩, ⟨false, 267752811069944⟩, ⟨false, 186783439052652⟩, ⟨false, 130744704868901⟩, ⟨false, 91775801865146⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S06G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨971, 800⟩ ⟨247, 200⟩ ⟨3, 1⟩ supCol3N15To19S06G0B0.c
      ⟨⟨false, 2491057731011979957⟩, ⟨false, 2491057731011979957⟩⟩ ⟨⟨false, 2391488606698774019⟩, ⟨false, 2391488606698774019⟩⟩ ⟨⟨false, 21405924647111312⟩, ⟨false, 21405924647111312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S06G0B0.highPanels =
      [some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 7169647138756280⟩, ⟨false, 6693188993308728⟩, ⟨false, 6275360658969079⟩, ⟨false, 5906411217403783⟩, ⟨false, 5578621176142202⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S06G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨971, 800⟩ ⟨247, 200⟩ ⟨3, 1⟩ ⟨462824081, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨80971, 100000⟩ ⟨1, 1⟩ supCol3N15To19S06G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5053, 25600⟩, [(⟨false, 14657682974865458⟩, ⟨false, 117857762242027733⟩), (⟨false, 14599580215367769⟩, ⟨false, 114838749473779556⟩), (⟨false, 14510953058462058⟩, ⟨false, 112009661783956522⟩), (⟨false, 14398388525357804⟩, ⟨false, 109354174602957515⟩), (⟨false, 14267370626478813⟩, ⟨false, 106857589232718804⟩)]⟩,
      some ⟨⟨5053, 25600⟩, ⟨7, 25⟩, [(⟨false, 3593939405029459⟩, ⟨false, 2885593996174281⟩), (⟨false, 3100154411432396⟩, ⟨false, 2356708545050663⟩), (⟨false, 2669061560849156⟩, ⟨false, 1927683777692652⟩), (⟨false, 2294346164069277⟩, ⟨false, 1579062394436224⟩), (⟨false, 1969766278209886⟩, ⟨false, 1295302376134531⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨167, 256⟩, [⟨false, 381918066482227⟩, ⟨false, 267752811069944⟩, ⟨false, 186783439052652⟩, ⟨false, 130744704868901⟩, ⟨false, 91775801865146⟩]⟩,
      some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 7169647138756280⟩, ⟨false, 6693188993308728⟩, ⟨false, 6275360658969079⟩, ⟨false, 5906411217403783⟩, ⟨false, 5578621176142202⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S06G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨971, 800⟩ ⟨247, 200⟩ ⟨3, 1⟩ ⟨462824081, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2491057731011979957⟩ ⟨80971, 100000⟩ ⟨1, 1⟩ supCol3N15To19S06G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N15To19S06G0B0_bds supCol3N15To19_a0_eq supCol3N15To19_endN_eq supCol3N15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨971, 800⟩ ⟨247, 200⟩ ⟨3, 1⟩ supCol3N15To19S06G0B0.c ⟨⟨false, 2491057731011979957⟩, ⟨false, 2491057731011979957⟩⟩ ⟨⟨false, 2391488606698774019⟩, ⟨false, 2391488606698774019⟩⟩ ⟨⟨false, 21405924647111312⟩, ⟨false, 21405924647111312⟩⟩ ⟨⟨false, 157096629027004790⟩, ⟨false, 157096629027004790⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S06G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S06G0B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨971, 800⟩ ⟨247, 200⟩ ⟨3, 1⟩ supCol3N15To19S06G0B0.c ⟨⟨false, 2491057731011979957⟩, ⟨false, 2491057731011979957⟩⟩ ⟨⟨false, 2391488606698774019⟩, ⟨false, 2391488606698774019⟩⟩ ⟨⟨false, 21405924647111312⟩, ⟨false, 21405924647111312⟩⟩ ⟨⟨false, 157096629027004790⟩, ⟨false, 157096629027004790⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S06G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S06G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨971, 800⟩ ⟨247, 200⟩ ⟨3, 1⟩ supCol3N15To19S06G0B0.c ⟨⟨false, 2491057731011979957⟩, ⟨false, 2491057731011979957⟩⟩ ⟨⟨false, 2391488606698774019⟩, ⟨false, 2391488606698774019⟩⟩ ⟨⟨false, 21405924647111312⟩, ⟨false, 21405924647111312⟩⟩ ⟨⟨false, 157096629027004790⟩, ⟨false, 157096629027004790⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S06G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨971, 800⟩ ⟨247, 200⟩ ⟨3, 1⟩ supCol3N15To19S06G0B0.c ⟨⟨false, 2491057731011979957⟩, ⟨false, 2491057731011979957⟩⟩ ⟨⟨false, 2391488606698774019⟩, ⟨false, 2391488606698774019⟩⟩ ⟨⟨false, 21405924647111312⟩, ⟨false, 21405924647111312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S06G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S06G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨971, 800⟩ ⟨247, 200⟩ ⟨3, 1⟩ supCol3N15To19S06G0B0.c ⟨⟨false, 2491057731011979957⟩, ⟨false, 2491057731011979957⟩⟩ ⟨⟨false, 2391488606698774019⟩, ⟨false, 2391488606698774019⟩⟩ ⟨⟨false, 21405924647111312⟩, ⟨false, 21405924647111312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S06G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S06G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨971, 800⟩ ⟨247, 200⟩ ⟨3, 1⟩ supCol3N15To19S06G0B0.c ⟨⟨false, 2491057731011979957⟩, ⟨false, 2491057731011979957⟩⟩ ⟨⟨false, 2391488606698774019⟩, ⟨false, 2391488606698774019⟩⟩ ⟨⟨false, 21405924647111312⟩, ⟨false, 21405924647111312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S06G0B0.highPanels))) = []))))))
    supCol3N15To19S06G0B0_fin

private theorem supCol3N15To19S06G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨971, 800⟩ ⟨247, 200⟩ ⟨3, 1⟩ ⟨462824081, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2491057731011979957⟩ supCol3N15To19S06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N15To19S06G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N15To19S06G0B0] at hsc
  cases hsc with
  | head => exact supCol3N15To19S06G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N15To19Strip06_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip06 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N15To19Strip06_head supCol3N15To19Strip06_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N15To19S06G0] at hgrp
  cases hgrp with
  | head => exact supCol3N15To19S06G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N15To19Strip07_dbase :
    computeStripDBaseHi supCol3N15To19Strip07.rhoLo supCol3N15To19Strip07.rhoHi supCol3N15To19Strip07.R
      supCol3N15To19Strip07.bRhoHiHi supCol3N15To19Strip07.bRhoLoHi supCol3N15To19Strip07.sRhoLo = some ⟨false, 2525501860481291906⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19Strip07_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip07 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S07G0_head :
    checkSupportHGroupHeader ⟨511, 400⟩ supCol3N15To19S07G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S07G0B0_bds :
    computeSubcellBounds ⟨247, 200⟩ ⟨511, 400⟩ ⟨3, 1⟩ ⟨456511841, 500000000⟩ ⟨false, 2525501860481291906⟩
      ⟨78277, 100000⟩ ⟨1, 1⟩ supCol3N15To19S07G0B0 =
      some (⟨⟨false, 2525501860481291906⟩, ⟨false, 2525501860481291906⟩⟩, ⟨⟨false, 2615484784736675716⟩, ⟨false, 2615484784736675716⟩⟩, ⟨⟨false, 25569044966393289⟩, ⟨false, 25569044966393289⟩⟩, ⟨⟨false, 171694792565221028⟩, ⟨false, 171694792565221028⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S07G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨247, 200⟩ ⟨511, 400⟩ ⟨3, 1⟩ supCol3N15To19S07G0B0.c
      ⟨⟨false, 2525501860481291906⟩, ⟨false, 2525501860481291906⟩⟩ ⟨⟨false, 2615484784736675716⟩, ⟨false, 2615484784736675716⟩⟩ ⟨⟨false, 25569044966393289⟩, ⟨false, 25569044966393289⟩⟩ ⟨⟨false, 171694792565221028⟩, ⟨false, 171694792565221028⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S07G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3361, 25600⟩, [(⟨false, 8303587680259134⟩, ⟨false, 105089290359042805⟩), (⟨false, 8542432700121536⟩, ⟨false, 103350897825570589⟩), (⟨false, 8756937005278000⟩, ⟨false, 101673015092743790⟩), (⟨false, 8948948918854077⟩, ⟨false, 100052976753081814⟩), (⟨false, 9120190501103766⟩, ⟨false, 98488339810009318⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S07G0B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨247, 200⟩ ⟨511, 400⟩ ⟨3, 1⟩ supCol3N15To19S07G0B0.c
      ⟨⟨false, 2525501860481291906⟩, ⟨false, 2525501860481291906⟩⟩ ⟨⟨false, 2615484784736675716⟩, ⟨false, 2615484784736675716⟩⟩ ⟨⟨false, 25569044966393289⟩, ⟨false, 25569044966393289⟩⟩ ⟨⟨false, 171694792565221028⟩, ⟨false, 171694792565221028⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S07G0B0.lowPanels =
      [some ⟨⟨3361, 25600⟩, ⟨7, 25⟩, [(⟨false, 11063138917548922⟩, ⟨false, 16575522989481028⟩), (⟨false, 10237785817442073⟩, ⟨false, 14743128549907588⟩), (⟨false, 9470307916693563⟩, ⟨false, 13140948484197496⟩), (⟨false, 8759235737224407⟩, ⟨false, 11735926780381413⟩), (⟨false, 8102104679752745⟩, ⟨false, 10500377515523510⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S07G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨247, 200⟩ ⟨511, 400⟩ ⟨3, 1⟩ supCol3N15To19S07G0B0.c
      ⟨⟨false, 2525501860481291906⟩, ⟨false, 2525501860481291906⟩⟩ ⟨⟨false, 2615484784736675716⟩, ⟨false, 2615484784736675716⟩⟩ ⟨⟨false, 25569044966393289⟩, ⟨false, 25569044966393289⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S07G0B0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨5671, 8192⟩, [⟨false, 411421649791899⟩, ⟨false, 289952486504294⟩, ⟨false, 205299456949131⟩, ⟨false, 145948829935713⟩, ⟨false, 104121962496468⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S07G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨247, 200⟩ ⟨511, 400⟩ ⟨3, 1⟩ supCol3N15To19S07G0B0.c
      ⟨⟨false, 2525501860481291906⟩, ⟨false, 2525501860481291906⟩⟩ ⟨⟨false, 2615484784736675716⟩, ⟨false, 2615484784736675716⟩⟩ ⟨⟨false, 25569044966393289⟩, ⟨false, 25569044966393289⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S07G0B0.highPanels =
      [some ⟨⟨5671, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7711738997431672⟩, ⟨false, 7194225965205309⟩, ⟨false, 6737502664884959⟩, ⟨false, 6331838126240460⟩, ⟨false, 5969825779049339⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S07G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨247, 200⟩ ⟨511, 400⟩ ⟨3, 1⟩ ⟨456511841, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨78277, 100000⟩ ⟨1, 1⟩ supCol3N15To19S07G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨3361, 25600⟩, [(⟨false, 8303587680259134⟩, ⟨false, 105089290359042805⟩), (⟨false, 8542432700121536⟩, ⟨false, 103350897825570589⟩), (⟨false, 8756937005278000⟩, ⟨false, 101673015092743790⟩), (⟨false, 8948948918854077⟩, ⟨false, 100052976753081814⟩), (⟨false, 9120190501103766⟩, ⟨false, 98488339810009318⟩)]⟩,
      some ⟨⟨3361, 25600⟩, ⟨7, 25⟩, [(⟨false, 11063138917548922⟩, ⟨false, 16575522989481028⟩), (⟨false, 10237785817442073⟩, ⟨false, 14743128549907588⟩), (⟨false, 9470307916693563⟩, ⟨false, 13140948484197496⟩), (⟨false, 8759235737224407⟩, ⟨false, 11735926780381413⟩), (⟨false, 8102104679752745⟩, ⟨false, 10500377515523510⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨5671, 8192⟩, [⟨false, 411421649791899⟩, ⟨false, 289952486504294⟩, ⟨false, 205299456949131⟩, ⟨false, 145948829935713⟩, ⟨false, 104121962496468⟩]⟩,
      some ⟨⟨5671, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7711738997431672⟩, ⟨false, 7194225965205309⟩, ⟨false, 6737502664884959⟩, ⟨false, 6331838126240460⟩, ⟨false, 5969825779049339⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S07G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨247, 200⟩ ⟨511, 400⟩ ⟨3, 1⟩ ⟨456511841, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2525501860481291906⟩ ⟨78277, 100000⟩ ⟨1, 1⟩ supCol3N15To19S07G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N15To19S07G0B0_bds supCol3N15To19_a0_eq supCol3N15To19_endN_eq supCol3N15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨247, 200⟩ ⟨511, 400⟩ ⟨3, 1⟩ supCol3N15To19S07G0B0.c ⟨⟨false, 2525501860481291906⟩, ⟨false, 2525501860481291906⟩⟩ ⟨⟨false, 2615484784736675716⟩, ⟨false, 2615484784736675716⟩⟩ ⟨⟨false, 25569044966393289⟩, ⟨false, 25569044966393289⟩⟩ ⟨⟨false, 171694792565221028⟩, ⟨false, 171694792565221028⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S07G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S07G0B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨247, 200⟩ ⟨511, 400⟩ ⟨3, 1⟩ supCol3N15To19S07G0B0.c ⟨⟨false, 2525501860481291906⟩, ⟨false, 2525501860481291906⟩⟩ ⟨⟨false, 2615484784736675716⟩, ⟨false, 2615484784736675716⟩⟩ ⟨⟨false, 25569044966393289⟩, ⟨false, 25569044966393289⟩⟩ ⟨⟨false, 171694792565221028⟩, ⟨false, 171694792565221028⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S07G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S07G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨247, 200⟩ ⟨511, 400⟩ ⟨3, 1⟩ supCol3N15To19S07G0B0.c ⟨⟨false, 2525501860481291906⟩, ⟨false, 2525501860481291906⟩⟩ ⟨⟨false, 2615484784736675716⟩, ⟨false, 2615484784736675716⟩⟩ ⟨⟨false, 25569044966393289⟩, ⟨false, 25569044966393289⟩⟩ ⟨⟨false, 171694792565221028⟩, ⟨false, 171694792565221028⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S07G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨247, 200⟩ ⟨511, 400⟩ ⟨3, 1⟩ supCol3N15To19S07G0B0.c ⟨⟨false, 2525501860481291906⟩, ⟨false, 2525501860481291906⟩⟩ ⟨⟨false, 2615484784736675716⟩, ⟨false, 2615484784736675716⟩⟩ ⟨⟨false, 25569044966393289⟩, ⟨false, 25569044966393289⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S07G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S07G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨247, 200⟩ ⟨511, 400⟩ ⟨3, 1⟩ supCol3N15To19S07G0B0.c ⟨⟨false, 2525501860481291906⟩, ⟨false, 2525501860481291906⟩⟩ ⟨⟨false, 2615484784736675716⟩, ⟨false, 2615484784736675716⟩⟩ ⟨⟨false, 25569044966393289⟩, ⟨false, 25569044966393289⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S07G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S07G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨247, 200⟩ ⟨511, 400⟩ ⟨3, 1⟩ supCol3N15To19S07G0B0.c ⟨⟨false, 2525501860481291906⟩, ⟨false, 2525501860481291906⟩⟩ ⟨⟨false, 2615484784736675716⟩, ⟨false, 2615484784736675716⟩⟩ ⟨⟨false, 25569044966393289⟩, ⟨false, 25569044966393289⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S07G0B0.highPanels))) = []))))))
    supCol3N15To19S07G0B0_fin

private theorem supCol3N15To19S07G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨247, 200⟩ ⟨511, 400⟩ ⟨3, 1⟩ ⟨456511841, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2525501860481291906⟩ supCol3N15To19S07G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N15To19S07G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N15To19S07G0B0] at hsc
  cases hsc with
  | head => exact supCol3N15To19S07G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N15To19Strip07_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip07 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N15To19Strip07_head supCol3N15To19Strip07_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N15To19S07G0] at hgrp
  cases hgrp with
  | head => exact supCol3N15To19S07G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N15To19Strip08_dbase :
    computeStripDBaseHi supCol3N15To19Strip08.rhoLo supCol3N15To19Strip08.rhoHi supCol3N15To19Strip08.R
      supCol3N15To19Strip08.bRhoHiHi supCol3N15To19Strip08.bRhoLoHi supCol3N15To19Strip08.sRhoLo = some ⟨false, 2560224640701973788⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19Strip08_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip08 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S08G0_head :
    checkSupportHGroupHeader ⟨33, 25⟩ supCol3N15To19S08G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S08G0B0_bds :
    computeSubcellBounds ⟨511, 400⟩ ⟨33, 25⟩ ⟨3, 1⟩ ⟨900640893, 1000000000⟩ ⟨false, 2560224640701973788⟩
      ⟨75757, 100000⟩ ⟨1, 1⟩ supCol3N15To19S08G0B0 =
      some (⟨⟨false, 2560224640701973788⟩, ⟨false, 2560224640701973788⟩⟩, ⟨⟨false, 2839480962774577417⟩, ⟨false, 2839480962774577417⟩⟩, ⟨⟨false, 29823708848907985⟩, ⟨false, 29823708848907985⟩⟩, ⟨⟨false, 185430297629701092⟩, ⟨false, 185430297629701092⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S08G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨511, 400⟩ ⟨33, 25⟩ ⟨3, 1⟩ supCol3N15To19S08G0B0.c
      ⟨⟨false, 2560224640701973788⟩, ⟨false, 2560224640701973788⟩⟩ ⟨⟨false, 2839480962774577417⟩, ⟨false, 2839480962774577417⟩⟩ ⟨⟨false, 29823708848907985⟩, ⟨false, 29823708848907985⟩⟩ ⟨⟨false, 185430297629701092⟩, ⟨false, 185430297629701092⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S08G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1369, 6400⟩, [(⟨false, 18508036218145954⟩, ⟨false, 120864406408254337⟩), (⟨false, 18343797816963595⟩, ⟨false, 117649201905562022⟩), (⟨false, 18149360819818875⟩, ⟨false, 114649631486142059⟩), (⟨false, 17932742676660201⟩, ⟨false, 111845549034982525⟩), (⟨false, 17700509676806414⟩, ⟨false, 109219013357912968⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S08G0B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨511, 400⟩ ⟨33, 25⟩ ⟨3, 1⟩ supCol3N15To19S08G0B0.c
      ⟨⟨false, 2560224640701973788⟩, ⟨false, 2560224640701973788⟩⟩ ⟨⟨false, 2839480962774577417⟩, ⟨false, 2839480962774577417⟩⟩ ⟨⟨false, 29823708848907985⟩, ⟨false, 29823708848907985⟩⟩ ⟨⟨false, 185430297629701092⟩, ⟨false, 185430297629701092⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S08G0B0.lowPanels =
      [some ⟨⟨1369, 6400⟩, ⟨7, 25⟩, [(⟨false, 3261081754413771⟩, ⟨false, 1941214691481822⟩), (⟨false, 2806305255143422⟩, ⟨false, 1566105414766126⟩), (⟨false, 2411695229089071⟩, ⟨false, 1265695862040966⟩), (⟨false, 2070760327686728⟩, ⟨false, 1024710928859402⟩), (⟨false, 1777164337439324⟩, ⟨false, 831072187414887⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S08G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨511, 400⟩ ⟨33, 25⟩ ⟨3, 1⟩ supCol3N15To19S08G0B0.c
      ⟨⟨false, 2560224640701973788⟩, ⟨false, 2560224640701973788⟩⟩ ⟨⟨false, 2839480962774577417⟩, ⟨false, 2839480962774577417⟩⟩ ⟨⟨false, 29823708848907985⟩, ⟨false, 29823708848907985⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N15To19S08G0B0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨5713, 8192⟩, [⟨false, 911551637528318⟩, ⟨false, 698203969783792⟩, ⟨false, 539366876383208⟩, ⟨false, 419656960983063⟩, ⟨false, 328459711328610⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S08G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨511, 400⟩ ⟨33, 25⟩ ⟨3, 1⟩ supCol3N15To19S08G0B0.c
      ⟨⟨false, 2560224640701973788⟩, ⟨false, 2560224640701973788⟩⟩ ⟨⟨false, 2839480962774577417⟩, ⟨false, 2839480962774577417⟩⟩ ⟨⟨false, 29823708848907985⟩, ⟨false, 29823708848907985⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N15To19S08G0B0.highPanels =
      [some ⟨⟨5713, 8192⟩, ⟨1023, 1024⟩, [⟨false, 8714200401563575⟩, ⟨false, 8186328394196964⟩, ⟨false, 7721555656912310⟩, ⟨false, 7309970991623556⟩, ⟨false, 6943554238435456⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N15To19S08G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨511, 400⟩ ⟨33, 25⟩ ⟨3, 1⟩ ⟨900640893, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨75757, 100000⟩ ⟨1, 1⟩ supCol3N15To19S08G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1369, 6400⟩, [(⟨false, 18508036218145954⟩, ⟨false, 120864406408254337⟩), (⟨false, 18343797816963595⟩, ⟨false, 117649201905562022⟩), (⟨false, 18149360819818875⟩, ⟨false, 114649631486142059⟩), (⟨false, 17932742676660201⟩, ⟨false, 111845549034982525⟩), (⟨false, 17700509676806414⟩, ⟨false, 109219013357912968⟩)]⟩,
      some ⟨⟨1369, 6400⟩, ⟨7, 25⟩, [(⟨false, 3261081754413771⟩, ⟨false, 1941214691481822⟩), (⟨false, 2806305255143422⟩, ⟨false, 1566105414766126⟩), (⟨false, 2411695229089071⟩, ⟨false, 1265695862040966⟩), (⟨false, 2070760327686728⟩, ⟨false, 1024710928859402⟩), (⟨false, 1777164337439324⟩, ⟨false, 831072187414887⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨5713, 8192⟩, [⟨false, 911551637528318⟩, ⟨false, 698203969783792⟩, ⟨false, 539366876383208⟩, ⟨false, 419656960983063⟩, ⟨false, 328459711328610⟩]⟩,
      some ⟨⟨5713, 8192⟩, ⟨1023, 1024⟩, [⟨false, 8714200401563575⟩, ⟨false, 8186328394196964⟩, ⟨false, 7721555656912310⟩, ⟨false, 7309970991623556⟩, ⟨false, 6943554238435456⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N15To19S08G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨511, 400⟩ ⟨33, 25⟩ ⟨3, 1⟩ ⟨900640893, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2560224640701973788⟩ ⟨75757, 100000⟩ ⟨1, 1⟩ supCol3N15To19S08G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N15To19S08G0B0_bds supCol3N15To19_a0_eq supCol3N15To19_endN_eq supCol3N15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨511, 400⟩ ⟨33, 25⟩ ⟨3, 1⟩ supCol3N15To19S08G0B0.c ⟨⟨false, 2560224640701973788⟩, ⟨false, 2560224640701973788⟩⟩ ⟨⟨false, 2839480962774577417⟩, ⟨false, 2839480962774577417⟩⟩ ⟨⟨false, 29823708848907985⟩, ⟨false, 29823708848907985⟩⟩ ⟨⟨false, 185430297629701092⟩, ⟨false, 185430297629701092⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S08G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S08G0B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨511, 400⟩ ⟨33, 25⟩ ⟨3, 1⟩ supCol3N15To19S08G0B0.c ⟨⟨false, 2560224640701973788⟩, ⟨false, 2560224640701973788⟩⟩ ⟨⟨false, 2839480962774577417⟩, ⟨false, 2839480962774577417⟩⟩ ⟨⟨false, 29823708848907985⟩, ⟨false, 29823708848907985⟩⟩ ⟨⟨false, 185430297629701092⟩, ⟨false, 185430297629701092⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S08G0B0.lowPanels)) (congrArg₂ List.append supCol3N15To19S08G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨511, 400⟩ ⟨33, 25⟩ ⟨3, 1⟩ supCol3N15To19S08G0B0.c ⟨⟨false, 2560224640701973788⟩, ⟨false, 2560224640701973788⟩⟩ ⟨⟨false, 2839480962774577417⟩, ⟨false, 2839480962774577417⟩⟩ ⟨⟨false, 29823708848907985⟩, ⟨false, 29823708848907985⟩⟩ ⟨⟨false, 185430297629701092⟩, ⟨false, 185430297629701092⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S08G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨511, 400⟩ ⟨33, 25⟩ ⟨3, 1⟩ supCol3N15To19S08G0B0.c ⟨⟨false, 2560224640701973788⟩, ⟨false, 2560224640701973788⟩⟩ ⟨⟨false, 2839480962774577417⟩, ⟨false, 2839480962774577417⟩⟩ ⟨⟨false, 29823708848907985⟩, ⟨false, 29823708848907985⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N15To19S08G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S08G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨511, 400⟩ ⟨33, 25⟩ ⟨3, 1⟩ supCol3N15To19S08G0B0.c ⟨⟨false, 2560224640701973788⟩, ⟨false, 2560224640701973788⟩⟩ ⟨⟨false, 2839480962774577417⟩, ⟨false, 2839480962774577417⟩⟩ ⟨⟨false, 29823708848907985⟩, ⟨false, 29823708848907985⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N15To19S08G0B0.highPanels)) (congrArg₂ List.append supCol3N15To19S08G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨511, 400⟩ ⟨33, 25⟩ ⟨3, 1⟩ supCol3N15To19S08G0B0.c ⟨⟨false, 2560224640701973788⟩, ⟨false, 2560224640701973788⟩⟩ ⟨⟨false, 2839480962774577417⟩, ⟨false, 2839480962774577417⟩⟩ ⟨⟨false, 29823708848907985⟩, ⟨false, 29823708848907985⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N15To19S08G0B0.highPanels))) = []))))))
    supCol3N15To19S08G0B0_fin

private theorem supCol3N15To19S08G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨511, 400⟩ ⟨33, 25⟩ ⟨3, 1⟩ ⟨900640893, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2560224640701973788⟩ supCol3N15To19S08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N15To19S08G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N15To19S08G0B0] at hsc
  cases hsc with
  | head => exact supCol3N15To19S08G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N15To19Strip08_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N15To19Strip08 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N15To19Strip08_head supCol3N15To19Strip08_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N15To19S08G0] at hgrp
  cases hgrp with
  | head => exact supCol3N15To19S08G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N15To19Cover_head :
    checkSupportCoverHeader supCol3N15To19Cover = true := by
  prawitz_kernel_rfl

theorem supCol3N15To19Cover_ok :
    checkSupportCoverSpec supCol3N15To19Cover = true := by
  refine checkSupportCoverSpec_of_strips supCol3N15To19Cover_head ?_
  intro strip hstrip
  change strip ∈ [supCol3N15To19Strip00, supCol3N15To19Strip01, supCol3N15To19Strip02, supCol3N15To19Strip03, supCol3N15To19Strip04, supCol3N15To19Strip05, supCol3N15To19Strip06, supCol3N15To19Strip07, supCol3N15To19Strip08] at hstrip
  cases hstrip with
  | head => exact supCol3N15To19Strip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact supCol3N15To19Strip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact supCol3N15To19Strip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact supCol3N15To19Strip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact supCol3N15To19Strip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact supCol3N15To19Strip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact supCol3N15To19Strip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact supCol3N15To19Strip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact supCol3N15To19Strip08_ok
                  | tail _ hstrip =>
                    nomatch hstrip

end BerryEsseen
