module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 02)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl02_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl02_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl02_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip02_dbase :
    computeStripDBaseHi supCol3N5Strip02.rhoLo supCol3N5Strip02.rhoHi supCol3N5Strip02.R
      supCol3N5Strip02.bRhoHiHi supCol3N5Strip02.bRhoLoHi supCol3N5Strip02.sRhoLo = some ⟨false, 2463844018478679828⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip02_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip02 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G0_head :
    checkSupportHGroupHeader ⟨615, 512⟩ supCol3N5S02G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G0B0_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨20813, 25000⟩ ⟨45813, 50000⟩ supCol3N5S02G0B0 =
      some (⟨⟨false, 2441232743227497131⟩, ⟨false, 2441232743227497131⟩⟩, ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩, ⟨⟨false, 15348155835539866⟩, ⟨false, 15348155835539866⟩⟩, ⟨⟨false, 133023377339665305⟩, ⟨false, 133023377339665305⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G0B0.c
      ⟨⟨false, 2441232743227497131⟩, ⟨false, 2441232743227497131⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15348155835539866⟩, ⟨false, 15348155835539866⟩⟩ ⟨⟨false, 133023377339665305⟩, ⟨false, 133023377339665305⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29250036958145947⟩, ⟨false, 191455487039586964⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G0B0.c
      ⟨⟨false, 2441232743227497131⟩, ⟨false, 2441232743227497131⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15348155835539866⟩, ⟨false, 15348155835539866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨183, 256⟩, [⟨false, 7394303529323665⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G0B0.c
      ⟨⟨false, 2441232743227497131⟩, ⟨false, 2441232743227497131⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15348155835539866⟩, ⟨false, 15348155835539866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G0B0.highPanels =
      [some ⟨⟨183, 256⟩, ⟨1023, 1024⟩, [⟨false, 20872799913117504⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨20813, 25000⟩ ⟨45813, 50000⟩ supCol3N5S02G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29250036958145947⟩, ⟨false, 191455487039586964⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨183, 256⟩, [⟨false, 7394303529323665⟩]⟩,
      some ⟨⟨183, 256⟩, ⟨1023, 1024⟩, [⟨false, 20872799913117504⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G0B0_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨20813, 25000⟩ ⟨45813, 50000⟩ supCol3N5S02G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G0B0_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G0B0.c ⟨⟨false, 2441232743227497131⟩, ⟨false, 2441232743227497131⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15348155835539866⟩, ⟨false, 15348155835539866⟩⟩ ⟨⟨false, 133023377339665305⟩, ⟨false, 133023377339665305⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S02G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G0B0.c ⟨⟨false, 2441232743227497131⟩, ⟨false, 2441232743227497131⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15348155835539866⟩, ⟨false, 15348155835539866⟩⟩ ⟨⟨false, 133023377339665305⟩, ⟨false, 133023377339665305⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S02G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G0B0.c ⟨⟨false, 2441232743227497131⟩, ⟨false, 2441232743227497131⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15348155835539866⟩, ⟨false, 15348155835539866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G0B0.highPanels)) (congrArg₂ List.append supCol3N5S02G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G0B0.c ⟨⟨false, 2441232743227497131⟩, ⟨false, 2441232743227497131⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15348155835539866⟩, ⟨false, 15348155835539866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G0B0.highPanels)) (congrArg₂ List.append supCol3N5S02G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G0B0.c ⟨⟨false, 2441232743227497131⟩, ⟨false, 2441232743227497131⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15348155835539866⟩, ⟨false, 15348155835539866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G0B0.highPanels))) = []))))))
    supCol3N5S02G0B0_fin

private theorem supCol3N5S02G0_ok :
    checkSupportHGroupSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ supCol3N5S02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S02G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S02G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S02G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S02G1_head :
    checkSupportHGroupHeader ⟨615, 512⟩ supCol3N5S02G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G1B0_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B0 =
      some (⟨⟨false, 2444457581304682363⟩, ⟨false, 2444457581304682363⟩⟩, ⟨⟨false, 2121663699176166313⟩, ⟨false, 2121663699176166313⟩⟩, ⟨⟨false, 12001457043032270⟩, ⟨false, 12001457043032270⟩⟩, ⟨⟨false, 117629664249827754⟩, ⟨false, 117629664249827754⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B0.c
      ⟨⟨false, 2444457581304682363⟩, ⟨false, 2444457581304682363⟩⟩ ⟨⟨false, 2121663699176166313⟩, ⟨false, 2121663699176166313⟩⟩ ⟨⟨false, 12001457043032270⟩, ⟨false, 12001457043032270⟩⟩ ⟨⟨false, 117629664249827754⟩, ⟨false, 117629664249827754⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28164082764785152⟩, ⟨false, 192020466466163018⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B0.c
      ⟨⟨false, 2444457581304682363⟩, ⟨false, 2444457581304682363⟩⟩ ⟨⟨false, 2121663699176166313⟩, ⟨false, 2121663699176166313⟩⟩ ⟨⟨false, 12001457043032270⟩, ⟨false, 12001457043032270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17195968650829234⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B0.c
      ⟨⟨false, 2444457581304682363⟩, ⟨false, 2444457581304682363⟩⟩ ⟨⟨false, 2121663699176166313⟩, ⟨false, 2121663699176166313⟩⟩ ⟨⟨false, 12001457043032270⟩, ⟨false, 12001457043032270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G1B0.highPanels =
      [some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11422070932142438⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28164082764785152⟩, ⟨false, 192020466466163018⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17195968650829234⟩]⟩,
      some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11422070932142438⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G1B0_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G1B0_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B0.c ⟨⟨false, 2444457581304682363⟩, ⟨false, 2444457581304682363⟩⟩ ⟨⟨false, 2121663699176166313⟩, ⟨false, 2121663699176166313⟩⟩ ⟨⟨false, 12001457043032270⟩, ⟨false, 12001457043032270⟩⟩ ⟨⟨false, 117629664249827754⟩, ⟨false, 117629664249827754⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S02G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B0.c ⟨⟨false, 2444457581304682363⟩, ⟨false, 2444457581304682363⟩⟩ ⟨⟨false, 2121663699176166313⟩, ⟨false, 2121663699176166313⟩⟩ ⟨⟨false, 12001457043032270⟩, ⟨false, 12001457043032270⟩⟩ ⟨⟨false, 117629664249827754⟩, ⟨false, 117629664249827754⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S02G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B0.c ⟨⟨false, 2444457581304682363⟩, ⟨false, 2444457581304682363⟩⟩ ⟨⟨false, 2121663699176166313⟩, ⟨false, 2121663699176166313⟩⟩ ⟨⟨false, 12001457043032270⟩, ⟨false, 12001457043032270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G1B0.highPanels)) (congrArg₂ List.append supCol3N5S02G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B0.c ⟨⟨false, 2444457581304682363⟩, ⟨false, 2444457581304682363⟩⟩ ⟨⟨false, 2121663699176166313⟩, ⟨false, 2121663699176166313⟩⟩ ⟨⟨false, 12001457043032270⟩, ⟨false, 12001457043032270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G1B0.highPanels)) (congrArg₂ List.append supCol3N5S02G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B0.c ⟨⟨false, 2444457581304682363⟩, ⟨false, 2444457581304682363⟩⟩ ⟨⟨false, 2121663699176166313⟩, ⟨false, 2121663699176166313⟩⟩ ⟨⟨false, 12001457043032270⟩, ⟨false, 12001457043032270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G1B0.highPanels))) = []))))))
    supCol3N5S02G1B0_fin

private theorem supCol3N5S02G1B1_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B1 =
      some (⟨⟨false, 2461491640237138765⟩, ⟨false, 2461491640237138765⟩⟩, ⟨⟨false, 2075855732081207605⟩, ⟨false, 2075855732081207605⟩⟩, ⟨⟨false, 14720400291345913⟩, ⟨false, 14720400291345913⟩⟩, ⟨⟨false, 130274579455523858⟩, ⟨false, 130274579455523858⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B1.c
      ⟨⟨false, 2461491640237138765⟩, ⟨false, 2461491640237138765⟩⟩ ⟨⟨false, 2075855732081207605⟩, ⟨false, 2075855732081207605⟩⟩ ⟨⟨false, 14720400291345913⟩, ⟨false, 14720400291345913⟩⟩ ⟨⟨false, 130274579455523858⟩, ⟨false, 130274579455523858⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 23794637142429946⟩, ⟨false, 189555593680121501⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B1_low1 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B1.c
      ⟨⟨false, 2461491640237138765⟩, ⟨false, 2461491640237138765⟩⟩ ⟨⟨false, 2075855732081207605⟩, ⟨false, 2075855732081207605⟩⟩ ⟨⟨false, 14720400291345913⟩, ⟨false, 14720400291345913⟩⟩ ⟨⟨false, 130274579455523858⟩, ⟨false, 130274579455523858⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G1B1.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4008853857308327⟩, ⟨false, 3111053952669726⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B1.c
      ⟨⟨false, 2461491640237138765⟩, ⟨false, 2461491640237138765⟩⟩ ⟨⟨false, 2075855732081207605⟩, ⟨false, 2075855732081207605⟩⟩ ⟨⟨false, 14720400291345913⟩, ⟨false, 14720400291345913⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G1B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10391950192071357⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B1.c
      ⟨⟨false, 2461491640237138765⟩, ⟨false, 2461491640237138765⟩⟩ ⟨⟨false, 2075855732081207605⟩, ⟨false, 2075855732081207605⟩⟩ ⟨⟨false, 14720400291345913⟩, ⟨false, 14720400291345913⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G1B1.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18241678578298708⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 23794637142429946⟩, ⟨false, 189555593680121501⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4008853857308327⟩, ⟨false, 3111053952669726⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10391950192071357⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18241678578298708⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G1B1_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G1B1_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B1.c ⟨⟨false, 2461491640237138765⟩, ⟨false, 2461491640237138765⟩⟩ ⟨⟨false, 2075855732081207605⟩, ⟨false, 2075855732081207605⟩⟩ ⟨⟨false, 14720400291345913⟩, ⟨false, 14720400291345913⟩⟩ ⟨⟨false, 130274579455523858⟩, ⟨false, 130274579455523858⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S02G1B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B1.c ⟨⟨false, 2461491640237138765⟩, ⟨false, 2461491640237138765⟩⟩ ⟨⟨false, 2075855732081207605⟩, ⟨false, 2075855732081207605⟩⟩ ⟨⟨false, 14720400291345913⟩, ⟨false, 14720400291345913⟩⟩ ⟨⟨false, 130274579455523858⟩, ⟨false, 130274579455523858⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S02G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B1.c ⟨⟨false, 2461491640237138765⟩, ⟨false, 2461491640237138765⟩⟩ ⟨⟨false, 2075855732081207605⟩, ⟨false, 2075855732081207605⟩⟩ ⟨⟨false, 14720400291345913⟩, ⟨false, 14720400291345913⟩⟩ ⟨⟨false, 130274579455523858⟩, ⟨false, 130274579455523858⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B1.c ⟨⟨false, 2461491640237138765⟩, ⟨false, 2461491640237138765⟩⟩ ⟨⟨false, 2075855732081207605⟩, ⟨false, 2075855732081207605⟩⟩ ⟨⟨false, 14720400291345913⟩, ⟨false, 14720400291345913⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G1B1.highPanels)) (congrArg₂ List.append supCol3N5S02G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B1.c ⟨⟨false, 2461491640237138765⟩, ⟨false, 2461491640237138765⟩⟩ ⟨⟨false, 2075855732081207605⟩, ⟨false, 2075855732081207605⟩⟩ ⟨⟨false, 14720400291345913⟩, ⟨false, 14720400291345913⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G1B1.highPanels)) (congrArg₂ List.append supCol3N5S02G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B1.c ⟨⟨false, 2461491640237138765⟩, ⟨false, 2461491640237138765⟩⟩ ⟨⟨false, 2075855732081207605⟩, ⟨false, 2075855732081207605⟩⟩ ⟨⟨false, 14720400291345913⟩, ⟨false, 14720400291345913⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G1B1.highPanels))) = []))))))
    supCol3N5S02G1B1_fin

private theorem supCol3N5S02G1B2_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B2 =
      some (⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩, ⟨⟨false, 1992460280148731697⟩, ⟨false, 1992460280148731697⟩⟩, ⟨⟨false, 16427340703709641⟩, ⟨false, 16427340703709641⟩⟩, ⟨⟨false, 137620617499015095⟩, ⟨false, 137620617499015095⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B2.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1992460280148731697⟩, ⟨false, 1992460280148731697⟩⟩ ⟨⟨false, 16427340703709641⟩, ⟨false, 16427340703709641⟩⟩ ⟨⟨false, 137620617499015095⟩, ⟨false, 137620617499015095⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16879061186533898⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B2.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1992460280148731697⟩, ⟨false, 1992460280148731697⟩⟩ ⟨⟨false, 16427340703709641⟩, ⟨false, 16427340703709641⟩⟩ ⟨⟨false, 137620617499015095⟩, ⟨false, 137620617499015095⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G1B2.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 10945910951472512⟩, ⟨false, 13179532345762739⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B2.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1992460280148731697⟩, ⟨false, 1992460280148731697⟩⟩ ⟨⟨false, 16427340703709641⟩, ⟨false, 16427340703709641⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G1B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5808268717053220⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B2.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1992460280148731697⟩, ⟨false, 1992460280148731697⟩⟩ ⟨⟨false, 16427340703709641⟩, ⟨false, 16427340703709641⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G1B2.highPanels =
      [some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22678912339075515⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16879061186533898⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 10945910951472512⟩, ⟨false, 13179532345762739⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5808268717053220⟩]⟩,
      some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22678912339075515⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G1B2_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G1B2_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B2.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1992460280148731697⟩, ⟨false, 1992460280148731697⟩⟩ ⟨⟨false, 16427340703709641⟩, ⟨false, 16427340703709641⟩⟩ ⟨⟨false, 137620617499015095⟩, ⟨false, 137620617499015095⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S02G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B2.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1992460280148731697⟩, ⟨false, 1992460280148731697⟩⟩ ⟨⟨false, 16427340703709641⟩, ⟨false, 16427340703709641⟩⟩ ⟨⟨false, 137620617499015095⟩, ⟨false, 137620617499015095⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S02G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B2.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1992460280148731697⟩, ⟨false, 1992460280148731697⟩⟩ ⟨⟨false, 16427340703709641⟩, ⟨false, 16427340703709641⟩⟩ ⟨⟨false, 137620617499015095⟩, ⟨false, 137620617499015095⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B2.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1992460280148731697⟩, ⟨false, 1992460280148731697⟩⟩ ⟨⟨false, 16427340703709641⟩, ⟨false, 16427340703709641⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G1B2.highPanels)) (congrArg₂ List.append supCol3N5S02G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B2.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1992460280148731697⟩, ⟨false, 1992460280148731697⟩⟩ ⟨⟨false, 16427340703709641⟩, ⟨false, 16427340703709641⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G1B2.highPanels)) (congrArg₂ List.append supCol3N5S02G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B2.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1992460280148731697⟩, ⟨false, 1992460280148731697⟩⟩ ⟨⟨false, 16427340703709641⟩, ⟨false, 16427340703709641⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G1B2.highPanels))) = []))))))
    supCol3N5S02G1B2_fin

private theorem supCol3N5S02G1B3_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B3 =
      some (⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩, ⟨⟨false, 1914034832759251398⟩, ⟨false, 1914034832759251398⟩⟩, ⟨⟨false, 17358627479421044⟩, ⟨false, 17358627479421044⟩⟩, ⟨⟨false, 141467787540075249⟩, ⟨false, 141467787540075249⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B3_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B3.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1914034832759251398⟩, ⟨false, 1914034832759251398⟩⟩ ⟨⟨false, 17358627479421044⟩, ⟨false, 17358627479421044⟩⟩ ⟨⟨false, 141467787540075249⟩, ⟨false, 141467787540075249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14515020004429483⟩, ⟨false, 173746568465170902⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B3_low1 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B3.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1914034832759251398⟩, ⟨false, 1914034832759251398⟩⟩ ⟨⟨false, 17358627479421044⟩, ⟨false, 17358627479421044⟩⟩ ⟨⟨false, 141467787540075249⟩, ⟨false, 141467787540075249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G1B3.lowPanels =
      [some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 13948420513308282⟩, ⟨false, 18774509989465148⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B3_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B3.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1914034832759251398⟩, ⟨false, 1914034832759251398⟩⟩ ⟨⟨false, 17358627479421044⟩, ⟨false, 17358627479421044⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G1B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨327, 512⟩, [⟨false, 4440028972771477⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B3_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B3.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1914034832759251398⟩, ⟨false, 1914034832759251398⟩⟩ ⟨⟨false, 17358627479421044⟩, ⟨false, 17358627479421044⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G1B3.highPanels =
      [some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 23735432102855583⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14515020004429483⟩, ⟨false, 173746568465170902⟩)]⟩,
      some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 13948420513308282⟩, ⟨false, 18774509989465148⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨327, 512⟩, [⟨false, 4440028972771477⟩]⟩,
      some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 23735432102855583⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G1B3_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G1B3_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B3.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1914034832759251398⟩, ⟨false, 1914034832759251398⟩⟩ ⟨⟨false, 17358627479421044⟩, ⟨false, 17358627479421044⟩⟩ ⟨⟨false, 141467787540075249⟩, ⟨false, 141467787540075249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S02G1B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B3.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1914034832759251398⟩, ⟨false, 1914034832759251398⟩⟩ ⟨⟨false, 17358627479421044⟩, ⟨false, 17358627479421044⟩⟩ ⟨⟨false, 141467787540075249⟩, ⟨false, 141467787540075249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S02G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B3.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1914034832759251398⟩, ⟨false, 1914034832759251398⟩⟩ ⟨⟨false, 17358627479421044⟩, ⟨false, 17358627479421044⟩⟩ ⟨⟨false, 141467787540075249⟩, ⟨false, 141467787540075249⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B3.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1914034832759251398⟩, ⟨false, 1914034832759251398⟩⟩ ⟨⟨false, 17358627479421044⟩, ⟨false, 17358627479421044⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G1B3.highPanels)) (congrArg₂ List.append supCol3N5S02G1B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B3.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1914034832759251398⟩, ⟨false, 1914034832759251398⟩⟩ ⟨⟨false, 17358627479421044⟩, ⟨false, 17358627479421044⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G1B3.highPanels)) (congrArg₂ List.append supCol3N5S02G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B3.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1914034832759251398⟩, ⟨false, 1914034832759251398⟩⟩ ⟨⟨false, 17358627479421044⟩, ⟨false, 17358627479421044⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G1B3.highPanels))) = []))))))
    supCol3N5S02G1B3_fin

private theorem supCol3N5S02G1B4_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B4 =
      some (⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩, ⟨⟨false, 1864551007739900131⟩, ⟨false, 1864551007739900131⟩⟩, ⟨⟨false, 17842420518702487⟩, ⟨false, 17842420518702487⟩⟩, ⟨⟨false, 143425626407035610⟩, ⟨false, 143425626407035610⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B4_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B4.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1864551007739900131⟩, ⟨false, 1864551007739900131⟩⟩ ⟨⟨false, 17842420518702487⟩, ⟨false, 17842420518702487⟩⟩ ⟨⟨false, 143425626407035610⟩, ⟨false, 143425626407035610⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨601, 3200⟩, [(⟨false, 9298070739125663⟩, ⟨false, 157901616094817749⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B4_low1 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B4.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1864551007739900131⟩, ⟨false, 1864551007739900131⟩⟩ ⟨⟨false, 17842420518702487⟩, ⟨false, 17842420518702487⟩⟩ ⟨⟨false, 143425626407035610⟩, ⟨false, 143425626407035610⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G1B4.lowPanels =
      [some ⟨⟨601, 3200⟩, ⟨9, 25⟩, [(⟨false, 19347533558024039⟩, ⟨false, 34596939099601594⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B4_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B4.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1864551007739900131⟩, ⟨false, 1864551007739900131⟩⟩ ⟨⟨false, 17842420518702487⟩, ⟨false, 17842420518702487⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G1B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3699024829451140⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B4_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B4.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1864551007739900131⟩, ⟨false, 1864551007739900131⟩⟩ ⟨⟨false, 17842420518702487⟩, ⟨false, 17842420518702487⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G1B4.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨6595, 7168⟩, [⟨false, 20910287340835338⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B4_high2 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B4.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1864551007739900131⟩, ⟨false, 1864551007739900131⟩⟩ ⟨⟨false, 17842420518702487⟩, ⟨false, 17842420518702487⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S02G1B4.highPanels =
      [some ⟨⟨6595, 7168⟩, ⟨1023, 1024⟩, [⟨false, 3434929617705745⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨601, 3200⟩, [(⟨false, 9298070739125663⟩, ⟨false, 157901616094817749⟩)]⟩,
      some ⟨⟨601, 3200⟩, ⟨9, 25⟩, [(⟨false, 19347533558024039⟩, ⟨false, 34596939099601594⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3699024829451140⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨6595, 7168⟩, [⟨false, 20910287340835338⟩]⟩,
      some ⟨⟨6595, 7168⟩, ⟨1023, 1024⟩, [⟨false, 3434929617705745⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G1B4_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G1B4_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B4.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1864551007739900131⟩, ⟨false, 1864551007739900131⟩⟩ ⟨⟨false, 17842420518702487⟩, ⟨false, 17842420518702487⟩⟩ ⟨⟨false, 143425626407035610⟩, ⟨false, 143425626407035610⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S02G1B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B4.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1864551007739900131⟩, ⟨false, 1864551007739900131⟩⟩ ⟨⟨false, 17842420518702487⟩, ⟨false, 17842420518702487⟩⟩ ⟨⟨false, 143425626407035610⟩, ⟨false, 143425626407035610⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S02G1B4_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B4.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1864551007739900131⟩, ⟨false, 1864551007739900131⟩⟩ ⟨⟨false, 17842420518702487⟩, ⟨false, 17842420518702487⟩⟩ ⟨⟨false, 143425626407035610⟩, ⟨false, 143425626407035610⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G1B4.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B4.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1864551007739900131⟩, ⟨false, 1864551007739900131⟩⟩ ⟨⟨false, 17842420518702487⟩, ⟨false, 17842420518702487⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G1B4.highPanels)) (congrArg₂ List.append supCol3N5S02G1B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B4.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1864551007739900131⟩, ⟨false, 1864551007739900131⟩⟩ ⟨⟨false, 17842420518702487⟩, ⟨false, 17842420518702487⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G1B4.highPanels)) (congrArg₂ List.append supCol3N5S02G1B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B4.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1864551007739900131⟩, ⟨false, 1864551007739900131⟩⟩ ⟨⟨false, 17842420518702487⟩, ⟨false, 17842420518702487⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S02G1B4.highPanels)) (congrArg₂ List.append supCol3N5S02G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B4.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1864551007739900131⟩, ⟨false, 1864551007739900131⟩⟩ ⟨⟨false, 17842420518702487⟩, ⟨false, 17842420518702487⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S02G1B4.highPanels))) = []))))))))
    supCol3N5S02G1B4_fin

private theorem supCol3N5S02G1B5_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B5 =
      some (⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩, ⟨⟨false, 1844887168426835376⟩, ⟨false, 1844887168426835376⟩⟩, ⟨⟨false, 18157142510667857⟩, ⟨false, 18157142510667857⟩⟩, ⟨⟨false, 144685037452945109⟩, ⟨false, 144685037452945109⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B5_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B5.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1844887168426835376⟩, ⟨false, 1844887168426835376⟩⟩ ⟨⟨false, 18157142510667857⟩, ⟨false, 18157142510667857⟩⟩ ⟨⟨false, 144685037452945109⟩, ⟨false, 144685037452945109⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G1B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4545318358245756⟩, ⟨false, 132165816667896046⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B5_low1 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B5.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1844887168426835376⟩, ⟨false, 1844887168426835376⟩⟩ ⟨⟨false, 18157142510667857⟩, ⟨false, 18157142510667857⟩⟩ ⟨⟨false, 144685037452945109⟩, ⟨false, 144685037452945109⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G1B5.lowPanels =
      [some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 19562863834518701⟩, ⟨false, 56325042399357080⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B5_low2 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B5.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1844887168426835376⟩, ⟨false, 1844887168426835376⟩⟩ ⟨⟨false, 18157142510667857⟩, ⟨false, 18157142510667857⟩⟩ ⟨⟨false, 144685037452945109⟩, ⟨false, 144685037452945109⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S02G1B5.lowPanels =
      [some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 3892453605403192⟩, ⟨false, 3447852258154799⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B5_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B5.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1844887168426835376⟩, ⟨false, 1844887168426835376⟩⟩ ⟨⟨false, 18157142510667857⟩, ⟨false, 18157142510667857⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G1B5.highPanels =
      [some ⟨⟨7, 20⟩, ⟨221, 400⟩, [⟨false, 3896419872699383⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B5_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B5.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1844887168426835376⟩, ⟨false, 1844887168426835376⟩⟩ ⟨⟨false, 18157142510667857⟩, ⟨false, 18157142510667857⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G1B5.highPanels =
      [some ⟨⟨221, 400⟩, ⟨369, 512⟩, [⟨false, 3658223541124763⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B5_high2 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B5.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1844887168426835376⟩, ⟨false, 1844887168426835376⟩⟩ ⟨⟨false, 18157142510667857⟩, ⟨false, 18157142510667857⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S02G1B5.highPanels =
      [some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 20947421737710250⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G1B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4545318358245756⟩, ⟨false, 132165816667896046⟩)]⟩,
      some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 19562863834518701⟩, ⟨false, 56325042399357080⟩)]⟩,
      some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 3892453605403192⟩, ⟨false, 3447852258154799⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨221, 400⟩, [⟨false, 3896419872699383⟩]⟩,
      some ⟨⟨221, 400⟩, ⟨369, 512⟩, [⟨false, 3658223541124763⟩]⟩,
      some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 20947421737710250⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G1B5_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨45813, 50000⟩ ⟨187439, 200000⟩ supCol3N5S02G1B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G1B5_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1844887168426835376⟩, ⟨false, 1844887168426835376⟩⟩ ⟨⟨false, 18157142510667857⟩, ⟨false, 18157142510667857⟩⟩ ⟨⟨false, 144685037452945109⟩, ⟨false, 144685037452945109⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S02G1B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1844887168426835376⟩, ⟨false, 1844887168426835376⟩⟩ ⟨⟨false, 18157142510667857⟩, ⟨false, 18157142510667857⟩⟩ ⟨⟨false, 144685037452945109⟩, ⟨false, 144685037452945109⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S02G1B5_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1844887168426835376⟩, ⟨false, 1844887168426835376⟩⟩ ⟨⟨false, 18157142510667857⟩, ⟨false, 18157142510667857⟩⟩ ⟨⟨false, 144685037452945109⟩, ⟨false, 144685037452945109⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S02G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S02G1B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1844887168426835376⟩, ⟨false, 1844887168426835376⟩⟩ ⟨⟨false, 18157142510667857⟩, ⟨false, 18157142510667857⟩⟩ ⟨⟨false, 144685037452945109⟩, ⟨false, 144685037452945109⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S02G1B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1844887168426835376⟩, ⟨false, 1844887168426835376⟩⟩ ⟨⟨false, 18157142510667857⟩, ⟨false, 18157142510667857⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G1B5.highPanels)) (congrArg₂ List.append supCol3N5S02G1B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1844887168426835376⟩, ⟨false, 1844887168426835376⟩⟩ ⟨⟨false, 18157142510667857⟩, ⟨false, 18157142510667857⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G1B5.highPanels)) (congrArg₂ List.append supCol3N5S02G1B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1844887168426835376⟩, ⟨false, 1844887168426835376⟩⟩ ⟨⟨false, 18157142510667857⟩, ⟨false, 18157142510667857⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S02G1B5.highPanels)) (congrArg₂ List.append supCol3N5S02G1B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G1B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1844887168426835376⟩, ⟨false, 1844887168426835376⟩⟩ ⟨⟨false, 18157142510667857⟩, ⟨false, 18157142510667857⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S02G1B5.highPanels))) = []))))))))
    supCol3N5S02G1B5_fin

private theorem supCol3N5S02G1_ok :
    checkSupportHGroupSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ supCol3N5S02G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S02G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S02G1B0, supCol3N5S02G1B1, supCol3N5S02G1B2, supCol3N5S02G1B3, supCol3N5S02G1B4, supCol3N5S02G1B5] at hsc
  cases hsc with
  | head => exact supCol3N5S02G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S02G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S02G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S02G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S02G1B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S02G1B5_ok
            | tail _ hsc =>
              nomatch hsc

private theorem supCol3N5S02G2_head :
    checkSupportHGroupHeader ⟨615, 512⟩ supCol3N5S02G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G2B0_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B0 =
      some (⟨⟨false, 2456796369634244896⟩, ⟨false, 2456796369634244896⟩⟩, ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩, ⟨⟨false, 13411174344265755⟩, ⟨false, 13411174344265755⟩⟩, ⟨⟨false, 124346416528726789⟩, ⟨false, 124346416528726789⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B0.c
      ⟨⟨false, 2456796369634244896⟩, ⟨false, 2456796369634244896⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 13411174344265755⟩, ⟨false, 13411174344265755⟩⟩ ⟨⟨false, 124346416528726789⟩, ⟨false, 124346416528726789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4169, 12800⟩, [(⟨false, 23743919729719034⟩, ⟨false, 190372818616892982⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B0_low1 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B0.c
      ⟨⟨false, 2456796369634244896⟩, ⟨false, 2456796369634244896⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 13411174344265755⟩, ⟨false, 13411174344265755⟩⟩ ⟨⟨false, 124346416528726789⟩, ⟨false, 124346416528726789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B0.lowPanels =
      [some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 3762952542832537⟩, ⟨false, 2772318960186137⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B0.c
      ⟨⟨false, 2456796369634244896⟩, ⟨false, 2456796369634244896⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 13411174344265755⟩, ⟨false, 13411174344265755⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6029, 7168⟩, [⟨false, 18124278454083617⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B0.c
      ⟨⟨false, 2456796369634244896⟩, ⟨false, 2456796369634244896⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 13411174344265755⟩, ⟨false, 13411174344265755⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B0.highPanels =
      [some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 10949200572797397⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4169, 12800⟩, [(⟨false, 23743919729719034⟩, ⟨false, 190372818616892982⟩)]⟩,
      some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 3762952542832537⟩, ⟨false, 2772318960186137⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6029, 7168⟩, [⟨false, 18124278454083617⟩]⟩,
      some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 10949200572797397⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G2B0_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G2B0_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B0.c ⟨⟨false, 2456796369634244896⟩, ⟨false, 2456796369634244896⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 13411174344265755⟩, ⟨false, 13411174344265755⟩⟩ ⟨⟨false, 124346416528726789⟩, ⟨false, 124346416528726789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B0.c ⟨⟨false, 2456796369634244896⟩, ⟨false, 2456796369634244896⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 13411174344265755⟩, ⟨false, 13411174344265755⟩⟩ ⟨⟨false, 124346416528726789⟩, ⟨false, 124346416528726789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B0.c ⟨⟨false, 2456796369634244896⟩, ⟨false, 2456796369634244896⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 13411174344265755⟩, ⟨false, 13411174344265755⟩⟩ ⟨⟨false, 124346416528726789⟩, ⟨false, 124346416528726789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B0.c ⟨⟨false, 2456796369634244896⟩, ⟨false, 2456796369634244896⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 13411174344265755⟩, ⟨false, 13411174344265755⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B0.highPanels)) (congrArg₂ List.append supCol3N5S02G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B0.c ⟨⟨false, 2456796369634244896⟩, ⟨false, 2456796369634244896⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 13411174344265755⟩, ⟨false, 13411174344265755⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B0.highPanels)) (congrArg₂ List.append supCol3N5S02G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B0.c ⟨⟨false, 2456796369634244896⟩, ⟨false, 2456796369634244896⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 13411174344265755⟩, ⟨false, 13411174344265755⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G2B0.highPanels))) = []))))))
    supCol3N5S02G2B0_fin

private theorem supCol3N5S02G2B1_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B1 =
      some (⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩, ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩, ⟨⟨false, 15932862306962836⟩, ⟨false, 15932862306962836⟩⟩, ⟨⟨false, 135533536748796281⟩, ⟨false, 135533536748796281⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B1_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B1.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15932862306962836⟩, ⟨false, 15932862306962836⟩⟩ ⟨⟨false, 135533536748796281⟩, ⟨false, 135533536748796281⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16641590339645965⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B1_low1 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B1.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15932862306962836⟩, ⟨false, 15932862306962836⟩⟩ ⟨⟨false, 135533536748796281⟩, ⟨false, 135533536748796281⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B1.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 10923900881765158⟩, ⟨false, 13179610427941208⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B1_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B1.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15932862306962836⟩, ⟨false, 15932862306962836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 8151606527646964⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B1_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B1.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15932862306962836⟩, ⟨false, 15932862306962836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B1.highPanels =
      [some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 20884645539254351⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16641590339645965⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 10923900881765158⟩, ⟨false, 13179610427941208⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 8151606527646964⟩]⟩,
      some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 20884645539254351⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G2B1_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G2B1_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B1.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15932862306962836⟩, ⟨false, 15932862306962836⟩⟩ ⟨⟨false, 135533536748796281⟩, ⟨false, 135533536748796281⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B1.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B1.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15932862306962836⟩, ⟨false, 15932862306962836⟩⟩ ⟨⟨false, 135533536748796281⟩, ⟨false, 135533536748796281⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B1.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B1.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15932862306962836⟩, ⟨false, 15932862306962836⟩⟩ ⟨⟨false, 135533536748796281⟩, ⟨false, 135533536748796281⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G2B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B1.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15932862306962836⟩, ⟨false, 15932862306962836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B1.highPanels)) (congrArg₂ List.append supCol3N5S02G2B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B1.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15932862306962836⟩, ⟨false, 15932862306962836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B1.highPanels)) (congrArg₂ List.append supCol3N5S02G2B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B1.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 15932862306962836⟩, ⟨false, 15932862306962836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G2B1.highPanels))) = []))))))
    supCol3N5S02G2B1_fin

private theorem supCol3N5S02G2B2_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B2 =
      some (⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩, ⟨⟨false, 2062171782097749146⟩, ⟨false, 2062171782097749146⟩⟩, ⟨⟨false, 17517871421445768⟩, ⟨false, 17517871421445768⟩⟩, ⟨⟨false, 142115202130956209⟩, ⟨false, 142115202130956209⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B2_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B2.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2062171782097749146⟩, ⟨false, 2062171782097749146⟩⟩ ⟨⟨false, 17517871421445768⟩, ⟨false, 17517871421445768⟩⟩ ⟨⟨false, 142115202130956209⟩, ⟨false, 142115202130956209⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11823572176156182⟩, ⟨false, 166667324362224020⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B2_low1 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B2.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2062171782097749146⟩, ⟨false, 2062171782097749146⟩⟩ ⟨⟨false, 17517871421445768⟩, ⟨false, 17517871421445768⟩⟩ ⟨⟨false, 142115202130956209⟩, ⟨false, 142115202130956209⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B2.lowPanels =
      [some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 16742363688026522⟩, ⟨false, 25845572257478986⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B2_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B2.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2062171782097749146⟩, ⟨false, 2062171782097749146⟩⟩ ⟨⟨false, 17517871421445768⟩, ⟨false, 17517871421445768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4083819380165784⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B2_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B2.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2062171782097749146⟩, ⟨false, 2062171782097749146⟩⟩ ⟨⟨false, 17517871421445768⟩, ⟨false, 17517871421445768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B2.highPanels =
      [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 24026327516304400⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11823572176156182⟩, ⟨false, 166667324362224020⟩)]⟩,
      some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 16742363688026522⟩, ⟨false, 25845572257478986⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4083819380165784⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 24026327516304400⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G2B2_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G2B2_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B2.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2062171782097749146⟩, ⟨false, 2062171782097749146⟩⟩ ⟨⟨false, 17517871421445768⟩, ⟨false, 17517871421445768⟩⟩ ⟨⟨false, 142115202130956209⟩, ⟨false, 142115202130956209⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B2.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B2.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2062171782097749146⟩, ⟨false, 2062171782097749146⟩⟩ ⟨⟨false, 17517871421445768⟩, ⟨false, 17517871421445768⟩⟩ ⟨⟨false, 142115202130956209⟩, ⟨false, 142115202130956209⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B2.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B2.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2062171782097749146⟩, ⟨false, 2062171782097749146⟩⟩ ⟨⟨false, 17517871421445768⟩, ⟨false, 17517871421445768⟩⟩ ⟨⟨false, 142115202130956209⟩, ⟨false, 142115202130956209⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G2B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B2.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2062171782097749146⟩, ⟨false, 2062171782097749146⟩⟩ ⟨⟨false, 17517871421445768⟩, ⟨false, 17517871421445768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B2.highPanels)) (congrArg₂ List.append supCol3N5S02G2B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B2.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2062171782097749146⟩, ⟨false, 2062171782097749146⟩⟩ ⟨⟨false, 17517871421445768⟩, ⟨false, 17517871421445768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B2.highPanels)) (congrArg₂ List.append supCol3N5S02G2B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B2.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2062171782097749146⟩, ⟨false, 2062171782097749146⟩⟩ ⟨⟨false, 17517871421445768⟩, ⟨false, 17517871421445768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G2B2.highPanels))) = []))))))
    supCol3N5S02G2B2_fin

private theorem supCol3N5S02G2B3_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B3 =
      some (⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩, ⟨⟨false, 1982497719641036455⟩, ⟨false, 1982497719641036455⟩⟩, ⟨⟨false, 17944785703788356⟩, ⟨false, 17944785703788356⟩⟩, ⟨⟨false, 143836467328209604⟩, ⟨false, 143836467328209604⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B3_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B3.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1982497719641036455⟩, ⟨false, 1982497719641036455⟩⟩ ⟨⟨false, 17944785703788356⟩, ⟨false, 17944785703788356⟩⟩ ⟨⟨false, 143836467328209604⟩, ⟨false, 143836467328209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4843095181471737⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B3_low1 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B3.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1982497719641036455⟩, ⟨false, 1982497719641036455⟩⟩ ⟨⟨false, 17944785703788356⟩, ⟨false, 17944785703788356⟩⟩ ⟨⟨false, 143836467328209604⟩, ⟨false, 143836467328209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B3.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨1733, 5120⟩, [(⟨false, 22095347340119974⟩, ⟨false, 56613958545491224⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B3_low2 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B3.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1982497719641036455⟩, ⟨false, 1982497719641036455⟩⟩ ⟨⟨false, 17944785703788356⟩, ⟨false, 17944785703788356⟩⟩ ⟨⟨false, 143836467328209604⟩, ⟨false, 143836467328209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S02G2B3.lowPanels =
      [some ⟨⟨1733, 5120⟩, ⟨9, 25⟩, [(⟨false, 1725357918879014⟩, ⟨false, 1285437653913719⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B3_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B3.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1982497719641036455⟩, ⟨false, 1982497719641036455⟩⟩ ⟨⟨false, 17944785703788356⟩, ⟨false, 17944785703788356⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3843833909995148⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B3_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B3.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1982497719641036455⟩, ⟨false, 1982497719641036455⟩⟩ ⟨⟨false, 17944785703788356⟩, ⟨false, 17944785703788356⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B3.highPanels =
      [some ⟨⟨421, 700⟩, ⟨789, 896⟩, [⟨false, 17177149464682679⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B3_high2 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B3.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1982497719641036455⟩, ⟨false, 1982497719641036455⟩⟩ ⟨⟨false, 17944785703788356⟩, ⟨false, 17944785703788356⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S02G2B3.highPanels =
      [some ⟨⟨789, 896⟩, ⟨1023, 1024⟩, [⟨false, 7012913328301034⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4843095181471737⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨1733, 5120⟩, [(⟨false, 22095347340119974⟩, ⟨false, 56613958545491224⟩)]⟩,
      some ⟨⟨1733, 5120⟩, ⟨9, 25⟩, [(⟨false, 1725357918879014⟩, ⟨false, 1285437653913719⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3843833909995148⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨789, 896⟩, [⟨false, 17177149464682679⟩]⟩,
      some ⟨⟨789, 896⟩, ⟨1023, 1024⟩, [⟨false, 7012913328301034⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G2B3_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G2B3_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B3.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1982497719641036455⟩, ⟨false, 1982497719641036455⟩⟩ ⟨⟨false, 17944785703788356⟩, ⟨false, 17944785703788356⟩⟩ ⟨⟨false, 143836467328209604⟩, ⟨false, 143836467328209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B3.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1982497719641036455⟩, ⟨false, 1982497719641036455⟩⟩ ⟨⟨false, 17944785703788356⟩, ⟨false, 17944785703788356⟩⟩ ⟨⟨false, 143836467328209604⟩, ⟨false, 143836467328209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B3_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B3.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1982497719641036455⟩, ⟨false, 1982497719641036455⟩⟩ ⟨⟨false, 17944785703788356⟩, ⟨false, 17944785703788356⟩⟩ ⟨⟨false, 143836467328209604⟩, ⟨false, 143836467328209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S02G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B3_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B3.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1982497719641036455⟩, ⟨false, 1982497719641036455⟩⟩ ⟨⟨false, 17944785703788356⟩, ⟨false, 17944785703788356⟩⟩ ⟨⟨false, 143836467328209604⟩, ⟨false, 143836467328209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S02G2B3.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B3.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1982497719641036455⟩, ⟨false, 1982497719641036455⟩⟩ ⟨⟨false, 17944785703788356⟩, ⟨false, 17944785703788356⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B3.highPanels)) (congrArg₂ List.append supCol3N5S02G2B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B3.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1982497719641036455⟩, ⟨false, 1982497719641036455⟩⟩ ⟨⟨false, 17944785703788356⟩, ⟨false, 17944785703788356⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B3.highPanels)) (congrArg₂ List.append supCol3N5S02G2B3_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B3.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1982497719641036455⟩, ⟨false, 1982497719641036455⟩⟩ ⟨⟨false, 17944785703788356⟩, ⟨false, 17944785703788356⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S02G2B3.highPanels)) (congrArg₂ List.append supCol3N5S02G2B3_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B3.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1982497719641036455⟩, ⟨false, 1982497719641036455⟩⟩ ⟨⟨false, 17944785703788356⟩, ⟨false, 17944785703788356⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S02G2B3.highPanels))) = []))))))))
    supCol3N5S02G2B3_fin

private theorem supCol3N5S02G2B4_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B4 =
      some (⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩, ⟨⟨false, 1958017224023300437⟩, ⟨false, 1958017224023300437⟩⟩, ⟨⟨false, 18053341567171416⟩, ⟨false, 18053341567171416⟩⟩, ⟨⟨false, 144270876211398265⟩, ⟨false, 144270876211398265⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B4_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B4.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1958017224023300437⟩, ⟨false, 1958017224023300437⟩⟩ ⟨⟨false, 18053341567171416⟩, ⟨false, 18053341567171416⟩⟩ ⟨⟨false, 144270876211398265⟩, ⟨false, 144270876211398265⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4857336916007064⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B4_low1 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B4.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1958017224023300437⟩, ⟨false, 1958017224023300437⟩⟩ ⟨⟨false, 18053341567171416⟩, ⟨false, 18053341567171416⟩⟩ ⟨⟨false, 144270876211398265⟩, ⟨false, 144270876211398265⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B4.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20097788856238853⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B4_low2 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B4.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1958017224023300437⟩, ⟨false, 1958017224023300437⟩⟩ ⟨⟨false, 18053341567171416⟩, ⟨false, 18053341567171416⟩⟩ ⟨⟨false, 144270876211398265⟩, ⟨false, 144270876211398265⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S02G2B4.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3751912014402900⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B4_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B4.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1958017224023300437⟩, ⟨false, 1958017224023300437⟩⟩ ⟨⟨false, 18053341567171416⟩, ⟨false, 18053341567171416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3739523014693864⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B4_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B4.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1958017224023300437⟩, ⟨false, 1958017224023300437⟩⟩ ⟨⟨false, 18053341567171416⟩, ⟨false, 18053341567171416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B4.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨2873, 3584⟩, [⟨false, 9269477577575715⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B4_high2 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B4.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1958017224023300437⟩, ⟨false, 1958017224023300437⟩⟩ ⟨⟨false, 18053341567171416⟩, ⟨false, 18053341567171416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S02G2B4.highPanels =
      [some ⟨⟨2873, 3584⟩, ⟨1023, 1024⟩, [⟨false, 14981659350188846⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4857336916007064⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20097788856238853⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3751912014402900⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3739523014693864⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨2873, 3584⟩, [⟨false, 9269477577575715⟩]⟩,
      some ⟨⟨2873, 3584⟩, ⟨1023, 1024⟩, [⟨false, 14981659350188846⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G2B4_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G2B4_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B4.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1958017224023300437⟩, ⟨false, 1958017224023300437⟩⟩ ⟨⟨false, 18053341567171416⟩, ⟨false, 18053341567171416⟩⟩ ⟨⟨false, 144270876211398265⟩, ⟨false, 144270876211398265⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B4.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1958017224023300437⟩, ⟨false, 1958017224023300437⟩⟩ ⟨⟨false, 18053341567171416⟩, ⟨false, 18053341567171416⟩⟩ ⟨⟨false, 144270876211398265⟩, ⟨false, 144270876211398265⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B4.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1958017224023300437⟩, ⟨false, 1958017224023300437⟩⟩ ⟨⟨false, 18053341567171416⟩, ⟨false, 18053341567171416⟩⟩ ⟨⟨false, 144270876211398265⟩, ⟨false, 144270876211398265⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S02G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B4.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1958017224023300437⟩, ⟨false, 1958017224023300437⟩⟩ ⟨⟨false, 18053341567171416⟩, ⟨false, 18053341567171416⟩⟩ ⟨⟨false, 144270876211398265⟩, ⟨false, 144270876211398265⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S02G2B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B4.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1958017224023300437⟩, ⟨false, 1958017224023300437⟩⟩ ⟨⟨false, 18053341567171416⟩, ⟨false, 18053341567171416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B4.highPanels)) (congrArg₂ List.append supCol3N5S02G2B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B4.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1958017224023300437⟩, ⟨false, 1958017224023300437⟩⟩ ⟨⟨false, 18053341567171416⟩, ⟨false, 18053341567171416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B4.highPanels)) (congrArg₂ List.append supCol3N5S02G2B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B4.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1958017224023300437⟩, ⟨false, 1958017224023300437⟩⟩ ⟨⟨false, 18053341567171416⟩, ⟨false, 18053341567171416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S02G2B4.highPanels)) (congrArg₂ List.append supCol3N5S02G2B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B4.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1958017224023300437⟩, ⟨false, 1958017224023300437⟩⟩ ⟨⟨false, 18053341567171416⟩, ⟨false, 18053341567171416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S02G2B4.highPanels))) = []))))))))
    supCol3N5S02G2B4_fin

private theorem supCol3N5S02G2B5_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B5 =
      some (⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩, ⟨⟨false, 1954120195990731738⟩, ⟨false, 1954120195990731738⟩⟩, ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩, ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B5_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B5.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1954120195990731738⟩, ⟨false, 1954120195990731738⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4860538632521228⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B5_low1 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B5.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1954120195990731738⟩, ⟨false, 1954120195990731738⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B5.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20109979754295850⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B5_low2 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B5.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1954120195990731738⟩, ⟨false, 1954120195990731738⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S02G2B5.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3753658138002337⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B5_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B5.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1954120195990731738⟩, ⟨false, 1954120195990731738⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B5.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3741719490861856⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B5_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B5.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1954120195990731738⟩, ⟨false, 1954120195990731738⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B5.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨11209, 14336⟩, [⟨false, 7500019941152955⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B5_high2 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B5.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1954120195990731738⟩, ⟨false, 1954120195990731738⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S02G2B5.highPanels =
      [some ⟨⟨11209, 14336⟩, ⟨1023, 1024⟩, [⟨false, 16735206153861812⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4860538632521228⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20109979754295850⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3753658138002337⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3741719490861856⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨11209, 14336⟩, [⟨false, 7500019941152955⟩]⟩,
      some ⟨⟨11209, 14336⟩, ⟨1023, 1024⟩, [⟨false, 16735206153861812⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G2B5_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G2B5_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1954120195990731738⟩, ⟨false, 1954120195990731738⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B5.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1954120195990731738⟩, ⟨false, 1954120195990731738⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B5.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B5_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1954120195990731738⟩, ⟨false, 1954120195990731738⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S02G2B5.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1954120195990731738⟩, ⟨false, 1954120195990731738⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S02G2B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1954120195990731738⟩, ⟨false, 1954120195990731738⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B5.highPanels)) (congrArg₂ List.append supCol3N5S02G2B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1954120195990731738⟩, ⟨false, 1954120195990731738⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B5.highPanels)) (congrArg₂ List.append supCol3N5S02G2B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1954120195990731738⟩, ⟨false, 1954120195990731738⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S02G2B5.highPanels)) (congrArg₂ List.append supCol3N5S02G2B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B5.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1954120195990731738⟩, ⟨false, 1954120195990731738⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S02G2B5.highPanels))) = []))))))))
    supCol3N5S02G2B5_fin

private theorem supCol3N5S02G2B6_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B6 =
      some (⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩, ⟨⟨false, 1953507509079405826⟩, ⟨false, 1953507509079405826⟩⟩, ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩, ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B6_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B6.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1953507509079405826⟩, ⟨false, 1953507509079405826⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B6.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4860538632436520⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B6_low1 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B6.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1953507509079405826⟩, ⟨false, 1953507509079405826⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B6.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20109979754295850⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B6_low2 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B6.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1953507509079405826⟩, ⟨false, 1953507509079405826⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S02G2B6.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3753567675786109⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B6_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B6.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1953507509079405826⟩, ⟨false, 1953507509079405826⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B6.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3741719490861856⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B6_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B6.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1953507509079405826⟩, ⟨false, 1953507509079405826⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B6.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨11209, 14336⟩, [⟨false, 7500019941152955⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B6_high2 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B6.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1953507509079405826⟩, ⟨false, 1953507509079405826⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S02G2B6.highPanels =
      [some ⟨⟨11209, 14336⟩, ⟨1023, 1024⟩, [⟨false, 16735206153861812⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B6_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B6 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4860538632436520⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20109979754295850⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3753567675786109⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3741719490861856⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨11209, 14336⟩, [⟨false, 7500019941152955⟩]⟩,
      some ⟨⟨11209, 14336⟩, ⟨1023, 1024⟩, [⟨false, 16735206153861812⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G2B6_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B6 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G2B6_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B6.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1953507509079405826⟩, ⟨false, 1953507509079405826⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B6.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B6_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B6.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1953507509079405826⟩, ⟨false, 1953507509079405826⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B6.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B6_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B6.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1953507509079405826⟩, ⟨false, 1953507509079405826⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S02G2B6.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B6_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B6.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1953507509079405826⟩, ⟨false, 1953507509079405826⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S02G2B6.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B6.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1953507509079405826⟩, ⟨false, 1953507509079405826⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B6.highPanels)) (congrArg₂ List.append supCol3N5S02G2B6_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B6.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1953507509079405826⟩, ⟨false, 1953507509079405826⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B6.highPanels)) (congrArg₂ List.append supCol3N5S02G2B6_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B6.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1953507509079405826⟩, ⟨false, 1953507509079405826⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S02G2B6.highPanels)) (congrArg₂ List.append supCol3N5S02G2B6_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B6.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1953507509079405826⟩, ⟨false, 1953507509079405826⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S02G2B6.highPanels))) = []))))))))
    supCol3N5S02G2B6_fin

private theorem supCol3N5S02G2B7_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B7 =
      some (⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩, ⟨⟨false, 1952111030974881581⟩, ⟨false, 1952111030974881581⟩⟩, ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩, ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B7_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B7.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1952111030974881581⟩, ⟨false, 1952111030974881581⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B7.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4860538632243315⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B7_low1 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B7.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1952111030974881581⟩, ⟨false, 1952111030974881581⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B7.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20109979754295850⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B7_low2 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B7.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1952111030974881581⟩, ⟨false, 1952111030974881581⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S02G2B7.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3753361811935312⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B7_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B7.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1952111030974881581⟩, ⟨false, 1952111030974881581⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B7.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3741719490861856⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B7_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B7.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1952111030974881581⟩, ⟨false, 1952111030974881581⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B7.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨11209, 14336⟩, [⟨false, 7500019941152955⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B7_high2 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B7.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1952111030974881581⟩, ⟨false, 1952111030974881581⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S02G2B7.highPanels =
      [some ⟨⟨11209, 14336⟩, ⟨1023, 1024⟩, [⟨false, 16735206153861812⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B7_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B7 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4860538632243315⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20109979754295850⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3753361811935312⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3741719490861856⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨11209, 14336⟩, [⟨false, 7500019941152955⟩]⟩,
      some ⟨⟨11209, 14336⟩, ⟨1023, 1024⟩, [⟨false, 16735206153861812⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G2B7_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B7 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G2B7_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B7.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1952111030974881581⟩, ⟨false, 1952111030974881581⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B7.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B7_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B7.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1952111030974881581⟩, ⟨false, 1952111030974881581⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B7.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B7_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B7.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1952111030974881581⟩, ⟨false, 1952111030974881581⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S02G2B7.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B7_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B7.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1952111030974881581⟩, ⟨false, 1952111030974881581⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S02G2B7.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B7.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1952111030974881581⟩, ⟨false, 1952111030974881581⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B7.highPanels)) (congrArg₂ List.append supCol3N5S02G2B7_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B7.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1952111030974881581⟩, ⟨false, 1952111030974881581⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B7.highPanels)) (congrArg₂ List.append supCol3N5S02G2B7_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B7.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1952111030974881581⟩, ⟨false, 1952111030974881581⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S02G2B7.highPanels)) (congrArg₂ List.append supCol3N5S02G2B7_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B7.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1952111030974881581⟩, ⟨false, 1952111030974881581⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S02G2B7.highPanels))) = []))))))))
    supCol3N5S02G2B7_fin

private theorem supCol3N5S02G2B8_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B8 =
      some (⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩, ⟨⟨false, 1935159298761511378⟩, ⟨false, 1935159298761511378⟩⟩, ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩, ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B8_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B8.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1935159298761511378⟩, ⟨false, 1935159298761511378⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B8.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4860538629883197⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B8_low1 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B8.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1935159298761511378⟩, ⟨false, 1935159298761511378⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B8.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20109979754295850⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B8_low2 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B8.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1935159298761511378⟩, ⟨false, 1935159298761511378⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S02G2B8.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3750898614728995⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B8_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B8.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1935159298761511378⟩, ⟨false, 1935159298761511378⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G2B8.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3741719490861856⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B8_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B8.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1935159298761511378⟩, ⟨false, 1935159298761511378⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G2B8.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨11209, 14336⟩, [⟨false, 7500019941152955⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B8_high2 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B8.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1935159298761511378⟩, ⟨false, 1935159298761511378⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S02G2B8.highPanels =
      [some ⟨⟨11209, 14336⟩, ⟨1023, 1024⟩, [⟨false, 16735206153861812⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G2B8_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B8 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4860538629883197⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20109979754295850⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3750898614728995⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3741719490861856⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨11209, 14336⟩, [⟨false, 7500019941152955⟩]⟩,
      some ⟨⟨11209, 14336⟩, ⟨1023, 1024⟩, [⟨false, 16735206153861812⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G2B8_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨187439, 200000⟩ ⟨95813, 100000⟩ supCol3N5S02G2B8 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G2B8_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B8.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1935159298761511378⟩, ⟨false, 1935159298761511378⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B8.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B8_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B8.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1935159298761511378⟩, ⟨false, 1935159298761511378⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B8.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B8_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B8.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1935159298761511378⟩, ⟨false, 1935159298761511378⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S02G2B8.lowPanels)) (congrArg₂ List.append supCol3N5S02G2B8_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B8.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1935159298761511378⟩, ⟨false, 1935159298761511378⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 144368531940117221⟩, ⟨false, 144368531940117221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S02G2B8.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B8.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1935159298761511378⟩, ⟨false, 1935159298761511378⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G2B8.highPanels)) (congrArg₂ List.append supCol3N5S02G2B8_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B8.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1935159298761511378⟩, ⟨false, 1935159298761511378⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G2B8.highPanels)) (congrArg₂ List.append supCol3N5S02G2B8_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B8.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1935159298761511378⟩, ⟨false, 1935159298761511378⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S02G2B8.highPanels)) (congrArg₂ List.append supCol3N5S02G2B8_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G2B8.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 1935159298761511378⟩, ⟨false, 1935159298761511378⟩⟩ ⟨⟨false, 18077790145524247⟩, ⟨false, 18077790145524247⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S02G2B8.highPanels))) = []))))))))
    supCol3N5S02G2B8_fin

private theorem supCol3N5S02G2_ok :
    checkSupportHGroupSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ supCol3N5S02G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S02G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S02G2B0, supCol3N5S02G2B1, supCol3N5S02G2B2, supCol3N5S02G2B3, supCol3N5S02G2B4, supCol3N5S02G2B5, supCol3N5S02G2B6, supCol3N5S02G2B7, supCol3N5S02G2B8] at hsc
  cases hsc with
  | head => exact supCol3N5S02G2B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S02G2B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S02G2B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S02G2B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S02G2B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S02G2B5_ok
            | tail _ hsc =>
              cases hsc with
              | head => exact supCol3N5S02G2B6_ok
              | tail _ hsc =>
                cases hsc with
                | head => exact supCol3N5S02G2B7_ok
                | tail _ hsc =>
                  cases hsc with
                  | head => exact supCol3N5S02G2B8_ok
                  | tail _ hsc =>
                    nomatch hsc

private theorem supCol3N5S02G3_head :
    checkSupportHGroupHeader ⟨615, 512⟩ supCol3N5S02G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G3B0_bds :
    computeSubcellBounds ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩ ⟨false, 2463844018478679828⟩
      ⟨95813, 100000⟩ ⟨1, 1⟩ supCol3N5S02G3B0 =
      some (⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩, ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩, ⟨⟨false, 16807058353765867⟩, ⟨false, 16807058353765867⟩⟩, ⟨⟨false, 139202079744660497⟩, ⟨false, 139202079744660497⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G3B0_low0 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G3B0.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 16807058353765867⟩, ⟨false, 16807058353765867⟩⟩ ⟨⟨false, 139202079744660497⟩, ⟨false, 139202079744660497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17059173154385647⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G3B0_low1 :
    evalSupportLowChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G3B0.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 16807058353765867⟩, ⟨false, 16807058353765867⟩⟩ ⟨⟨false, 139202079744660497⟩, ⟨false, 139202079744660497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G3B0.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11060484248307060⟩, ⟨false, 13179532345762739⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G3B0_high0 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G3B0.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 16807058353765867⟩, ⟨false, 16807058353765867⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S02G3B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5639872252187290⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G3B0_high1 :
    evalSupportHighChunk16 [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G3B0.c
      ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 16807058353765867⟩, ⟨false, 16807058353765867⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S02G3B0.highPanels =
      [some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22678912339075515⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S02G3B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨95813, 100000⟩ ⟨1, 1⟩ supCol3N5S02G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17059173154385647⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11060484248307060⟩, ⟨false, 13179532345762739⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5639872252187290⟩]⟩,
      some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22678912339075515⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S02G3B0_ok :
    checkSupportSubcellSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ ⟨95813, 100000⟩ ⟨1, 1⟩ supCol3N5S02G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S02G3B0_bds supCol3N5Sl02_a0_eq supCol3N5Sl02_endN_eq supCol3N5Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G3B0.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 16807058353765867⟩, ⟨false, 16807058353765867⟩⟩ ⟨⟨false, 139202079744660497⟩, ⟨false, 139202079744660497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S02G3B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G3B0.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 16807058353765867⟩, ⟨false, 16807058353765867⟩⟩ ⟨⟨false, 139202079744660497⟩, ⟨false, 139202079744660497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S02G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G3B0.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 16807058353765867⟩, ⟨false, 16807058353765867⟩⟩ ⟨⟨false, 139202079744660497⟩, ⟨false, 139202079744660497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G3B0.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 16807058353765867⟩, ⟨false, 16807058353765867⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S02G3B0.highPanels)) (congrArg₂ List.append supCol3N5S02G3B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G3B0.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 16807058353765867⟩, ⟨false, 16807058353765867⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S02G3B0.highPanels)) (congrArg₂ List.append supCol3N5S02G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ supCol3N5S02G3B0.c ⟨⟨false, 2463844018478679828⟩, ⟨false, 2463844018478679828⟩⟩ ⟨⟨false, 2122561032120448220⟩, ⟨false, 2122561032120448220⟩⟩ ⟨⟨false, 16807058353765867⟩, ⟨false, 16807058353765867⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S02G3B0.highPanels))) = []))))))
    supCol3N5S02G3B0_fin

private theorem supCol3N5S02G3_ok :
    checkSupportHGroupSpec [5] ⟨1537, 1280⟩ ⟨615, 512⟩ ⟨13, 5⟩ ⟨467936077, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463844018478679828⟩ supCol3N5S02G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S02G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S02G3B0] at hsc
  cases hsc with
  | head => exact supCol3N5S02G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip02_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip02 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip02_head supCol3N5Strip02_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S02G0, supCol3N5S02G1, supCol3N5S02G2, supCol3N5S02G3] at hgrp
  cases hgrp with
  | head => exact supCol3N5S02G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S02G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S02G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N5S02G3_ok
        | tail _ hgrp =>
          nomatch hgrp

end BerryEsseen
