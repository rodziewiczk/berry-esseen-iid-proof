module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN10To14AData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `10 ≤ n ≤ 14` on `[15/8, 21/5]` (`R = 2r + 5/2`) — Kernel Verification (Slice 01)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN10To14ASl01_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14ASl01_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14ASl01_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip02_dbase :
    computeStripDBaseHi supTailN10To14AStrip02.rhoLo supTailN10To14AStrip02.rhoHi supTailN10To14AStrip02.R
      supTailN10To14AStrip02.bRhoHiHi supTailN10To14AStrip02.bRhoLoHi supTailN10To14AStrip02.sRhoLo = some ⟨false, 3810899308823085708⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip02_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip02 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS02G0_head :
    checkSupportHGroupHeader ⟨693, 320⟩ supTailN10To14AS02G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS02G0B0_bds :
    computeSubcellBounds ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩ ⟨false, 3810899308823085708⟩
      ⟨1443, 3125⟩ ⟨2284, 3125⟩ supTailN10To14AS02G0B0 =
      some (⟨⟨false, 3339442902701255301⟩, ⟨false, 3339442902701255301⟩⟩, ⟨⟨false, 11319205376885108407⟩, ⟨false, 11319205376885108407⟩⟩, ⟨⟨false, 134579926564463746⟩, ⟨false, 134579926564463746⟩⟩, ⟨⟨false, 393903657541511687⟩, ⟨false, 393903657541511687⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G0B0.c
      ⟨⟨false, 3339442902701255301⟩, ⟨false, 3339442902701255301⟩⟩ ⟨⟨false, 11319205376885108407⟩, ⟨false, 11319205376885108407⟩⟩ ⟨⟨false, 134579926564463746⟩, ⟨false, 134579926564463746⟩⟩ ⟨⟨false, 393903657541511687⟩, ⟨false, 393903657541511687⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS02G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨33, 100⟩, [(⟨false, 64412168026326513⟩, ⟨false, 185340883063847766⟩), (⟨false, 64766949135471183⟩, ⟨false, 178513135460694729⟩), (⟨false, 64836086183932666⟩, ⟨false, 172322946263767279⟩), (⟨false, 64700243550662645⟩, ⟨false, 166688226325184137⟩), (⟨false, 64422111695460372⟩, ⟨false, 161539368001561205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G0B0.c
      ⟨⟨false, 3339442902701255301⟩, ⟨false, 3339442902701255301⟩⟩ ⟨⟨false, 11319205376885108407⟩, ⟨false, 11319205376885108407⟩⟩ ⟨⟨false, 134579926564463746⟩, ⟨false, 134579926564463746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS02G0B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨1683, 2048⟩, [⟨false, 32207701844216414⟩, ⟨false, 26501087937824153⟩, ⟨false, 21916466047588668⟩, ⟨false, 18219155644680153⟩, ⟨false, 15225476754927843⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G0B0.c
      ⟨⟨false, 3339442902701255301⟩, ⟨false, 3339442902701255301⟩⟩ ⟨⟨false, 11319205376885108407⟩, ⟨false, 11319205376885108407⟩⟩ ⟨⟨false, 134579926564463746⟩, ⟨false, 134579926564463746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS02G0B0.highPanels =
      [some ⟨⟨1683, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12692309909702984⟩, ⟨false, 12259545925759992⟩, ⟨false, 11847510395374825⟩, ⟨false, 11455056401188007⟩, ⟨false, 11081104834181724⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨1443, 3125⟩ ⟨2284, 3125⟩ supTailN10To14AS02G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨33, 100⟩, [(⟨false, 64412168026326513⟩, ⟨false, 185340883063847766⟩), (⟨false, 64766949135471183⟩, ⟨false, 178513135460694729⟩), (⟨false, 64836086183932666⟩, ⟨false, 172322946263767279⟩), (⟨false, 64700243550662645⟩, ⟨false, 166688226325184137⟩), (⟨false, 64422111695460372⟩, ⟨false, 161539368001561205⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨1683, 2048⟩, [⟨false, 32207701844216414⟩, ⟨false, 26501087937824153⟩, ⟨false, 21916466047588668⟩, ⟨false, 18219155644680153⟩, ⟨false, 15225476754927843⟩]⟩,
      some ⟨⟨1683, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12692309909702984⟩, ⟨false, 12259545925759992⟩, ⟨false, 11847510395374825⟩, ⟨false, 11455056401188007⟩, ⟨false, 11081104834181724⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS02G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3810899308823085708⟩ ⟨1443, 3125⟩ ⟨2284, 3125⟩ supTailN10To14AS02G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS02G0B0_bds supTailN10To14ASl01_a0_eq supTailN10To14ASl01_endN_eq supTailN10To14ASl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G0B0.c ⟨⟨false, 3339442902701255301⟩, ⟨false, 3339442902701255301⟩⟩ ⟨⟨false, 11319205376885108407⟩, ⟨false, 11319205376885108407⟩⟩ ⟨⟨false, 134579926564463746⟩, ⟨false, 134579926564463746⟩⟩ ⟨⟨false, 393903657541511687⟩, ⟨false, 393903657541511687⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS02G0B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS02G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G0B0.c ⟨⟨false, 3339442902701255301⟩, ⟨false, 3339442902701255301⟩⟩ ⟨⟨false, 11319205376885108407⟩, ⟨false, 11319205376885108407⟩⟩ ⟨⟨false, 134579926564463746⟩, ⟨false, 134579926564463746⟩⟩ ⟨⟨false, 393903657541511687⟩, ⟨false, 393903657541511687⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS02G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G0B0.c ⟨⟨false, 3339442902701255301⟩, ⟨false, 3339442902701255301⟩⟩ ⟨⟨false, 11319205376885108407⟩, ⟨false, 11319205376885108407⟩⟩ ⟨⟨false, 134579926564463746⟩, ⟨false, 134579926564463746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS02G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS02G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G0B0.c ⟨⟨false, 3339442902701255301⟩, ⟨false, 3339442902701255301⟩⟩ ⟨⟨false, 11319205376885108407⟩, ⟨false, 11319205376885108407⟩⟩ ⟨⟨false, 134579926564463746⟩, ⟨false, 134579926564463746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS02G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS02G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G0B0.c ⟨⟨false, 3339442902701255301⟩, ⟨false, 3339442902701255301⟩⟩ ⟨⟨false, 11319205376885108407⟩, ⟨false, 11319205376885108407⟩⟩ ⟨⟨false, 134579926564463746⟩, ⟨false, 134579926564463746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS02G0B0.highPanels))) = []))))))
    supTailN10To14AS02G0B0_fin

private theorem supTailN10To14AS02G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3810899308823085708⟩ supTailN10To14AS02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS02G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS02G0B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS02G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS02G1_head :
    checkSupportHGroupHeader ⟨693, 320⟩ supTailN10To14AS02G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS02G1B0_bds :
    computeSubcellBounds ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩ ⟨false, 3810899308823085708⟩
      ⟨2284, 3125⟩ ⟨5409, 6250⟩ supTailN10To14AS02G1B0 =
      some (⟨⟨false, 3456981737203311700⟩, ⟨false, 3456981737203311700⟩⟩, ⟨⟨false, 12118498173956777210⟩, ⟨false, 12118498173956777210⟩⟩, ⟨⟨false, 116818296567474804⟩, ⟨false, 116818296567474804⟩⟩, ⟨⟨false, 366990907576988777⟩, ⟨false, 366990907576988777⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G1B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B0.c
      ⟨⟨false, 3456981737203311700⟩, ⟨false, 3456981737203311700⟩⟩ ⟨⟨false, 12118498173956777210⟩, ⟨false, 12118498173956777210⟩⟩ ⟨⟨false, 116818296567474804⟩, ⟨false, 116818296567474804⟩⟩ ⟨⟨false, 366990907576988777⟩, ⟨false, 366990907576988777⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS02G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 56987217626918195⟩, ⟨false, 193561627420884023⟩), (⟨false, 56793532592501289⟩, ⟨false, 186406779196364020⟩), (⟨false, 56333129227377605⟩, ⟨false, 179925644632852090⟩), (⟨false, 55683046569152452⟩, ⟨false, 174030466949164651⟩), (⟨false, 54902546623678913⟩, ⟨false, 168647006345832963⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G1B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B0.c
      ⟨⟨false, 3456981737203311700⟩, ⟨false, 3456981737203311700⟩⟩ ⟨⟨false, 12118498173956777210⟩, ⟨false, 12118498173956777210⟩⟩ ⟨⟨false, 116818296567474804⟩, ⟨false, 116818296567474804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS02G1B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨929, 1152⟩, [⟨false, 31199267622952844⟩, ⟨false, 25593191819957036⟩, ⟨false, 21062116829180756⟩, ⟨false, 17391000338654143⟩, ⟨false, 14409042863360444⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G1B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B0.c
      ⟨⟨false, 3456981737203311700⟩, ⟨false, 3456981737203311700⟩⟩ ⟨⟨false, 12118498173956777210⟩, ⟨false, 12118498173956777210⟩⟩ ⟨⟨false, 116818296567474804⟩, ⟨false, 116818296567474804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS02G1B0.highPanels =
      [some ⟨⟨929, 1152⟩, ⟨1023, 1024⟩, [⟨false, 13678619101877739⟩, ⟨false, 13100566688108572⟩, ⟨false, 12555101060530281⟩, ⟨false, 12040089332181813⟩, ⟨false, 11555792651026663⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G1B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2284, 3125⟩ ⟨5409, 6250⟩ supTailN10To14AS02G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 56987217626918195⟩, ⟨false, 193561627420884023⟩), (⟨false, 56793532592501289⟩, ⟨false, 186406779196364020⟩), (⟨false, 56333129227377605⟩, ⟨false, 179925644632852090⟩), (⟨false, 55683046569152452⟩, ⟨false, 174030466949164651⟩), (⟨false, 54902546623678913⟩, ⟨false, 168647006345832963⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨929, 1152⟩, [⟨false, 31199267622952844⟩, ⟨false, 25593191819957036⟩, ⟨false, 21062116829180756⟩, ⟨false, 17391000338654143⟩, ⟨false, 14409042863360444⟩]⟩,
      some ⟨⟨929, 1152⟩, ⟨1023, 1024⟩, [⟨false, 13678619101877739⟩, ⟨false, 13100566688108572⟩, ⟨false, 12555101060530281⟩, ⟨false, 12040089332181813⟩, ⟨false, 11555792651026663⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS02G1B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3810899308823085708⟩ ⟨2284, 3125⟩ ⟨5409, 6250⟩ supTailN10To14AS02G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS02G1B0_bds supTailN10To14ASl01_a0_eq supTailN10To14ASl01_endN_eq supTailN10To14ASl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B0.c ⟨⟨false, 3456981737203311700⟩, ⟨false, 3456981737203311700⟩⟩ ⟨⟨false, 12118498173956777210⟩, ⟨false, 12118498173956777210⟩⟩ ⟨⟨false, 116818296567474804⟩, ⟨false, 116818296567474804⟩⟩ ⟨⟨false, 366990907576988777⟩, ⟨false, 366990907576988777⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS02G1B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS02G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B0.c ⟨⟨false, 3456981737203311700⟩, ⟨false, 3456981737203311700⟩⟩ ⟨⟨false, 12118498173956777210⟩, ⟨false, 12118498173956777210⟩⟩ ⟨⟨false, 116818296567474804⟩, ⟨false, 116818296567474804⟩⟩ ⟨⟨false, 366990907576988777⟩, ⟨false, 366990907576988777⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS02G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B0.c ⟨⟨false, 3456981737203311700⟩, ⟨false, 3456981737203311700⟩⟩ ⟨⟨false, 12118498173956777210⟩, ⟨false, 12118498173956777210⟩⟩ ⟨⟨false, 116818296567474804⟩, ⟨false, 116818296567474804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS02G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS02G1B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B0.c ⟨⟨false, 3456981737203311700⟩, ⟨false, 3456981737203311700⟩⟩ ⟨⟨false, 12118498173956777210⟩, ⟨false, 12118498173956777210⟩⟩ ⟨⟨false, 116818296567474804⟩, ⟨false, 116818296567474804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS02G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS02G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B0.c ⟨⟨false, 3456981737203311700⟩, ⟨false, 3456981737203311700⟩⟩ ⟨⟨false, 12118498173956777210⟩, ⟨false, 12118498173956777210⟩⟩ ⟨⟨false, 116818296567474804⟩, ⟨false, 116818296567474804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS02G1B0.highPanels))) = []))))))
    supTailN10To14AS02G1B0_fin

private theorem supTailN10To14AS02G1B1_bds :
    computeSubcellBounds ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩ ⟨false, 3810899308823085708⟩
      ⟨2284, 3125⟩ ⟨5409, 6250⟩ supTailN10To14AS02G1B1 =
      some (⟨⟨false, 3492758708274151755⟩, ⟨false, 3492758708274151755⟩⟩, ⟨⟨false, 11988933176943863326⟩, ⟨false, 11988933176943863326⟩⟩, ⟨⟨false, 133090250206558682⟩, ⟨false, 133090250206558682⟩⟩, ⟨⟨false, 391717514947503161⟩, ⟨false, 391717514947503161⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G1B1_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B1.c
      ⟨⟨false, 3492758708274151755⟩, ⟨false, 3492758708274151755⟩⟩ ⟨⟨false, 11988933176943863326⟩, ⟨false, 11988933176943863326⟩⟩ ⟨⟨false, 133090250206558682⟩, ⟨false, 133090250206558682⟩⟩ ⟨⟨false, 391717514947503161⟩, ⟨false, 391717514947503161⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS02G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 8138267498615950⟩, ⟨false, 132840841303816688⟩), (⟨false, 8749220454051517⟩, ⟨false, 131288747849865486⟩), (⟨false, 9329381330746579⟩, ⟨false, 129771741104272614⟩), (⟨false, 9880077692678912⟩, ⟨false, 128288907087797669⟩), (⟨false, 10402583050180985⟩, ⟨false, 126839235094827803⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G1B1_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B1.c
      ⟨⟨false, 3492758708274151755⟩, ⟨false, 3492758708274151755⟩⟩ ⟨⟨false, 11988933176943863326⟩, ⟨false, 11988933176943863326⟩⟩ ⟨⟨false, 133090250206558682⟩, ⟨false, 133090250206558682⟩⟩ ⟨⟨false, 391717514947503161⟩, ⟨false, 391717514947503161⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS02G1B1.lowPanels =
      [some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 37679882141716789⟩, ⟨false, 58505389289106367⟩), (⟨false, 37376516180861309⟩, ⟨false, 53605861801340728⟩), (⟨false, 36818811326569556⟩, ⟨false, 49189984373440814⟩), (⟨false, 36066428364055049⟩, ⟨false, 45202906607618632⟩), (⟨false, 35168229216334491⟩, ⟨false, 41596677211684466⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G1B1_low2 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B1.c
      ⟨⟨false, 3492758708274151755⟩, ⟨false, 3492758708274151755⟩⟩ ⟨⟨false, 11988933176943863326⟩, ⟨false, 11988933176943863326⟩⟩ ⟨⟨false, 133090250206558682⟩, ⟨false, 133090250206558682⟩⟩ ⟨⟨false, 391717514947503161⟩, ⟨false, 391717514947503161⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supTailN10To14AS02G1B1.lowPanels =
      [some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 9088876542534502⟩, ⟨false, 3792074175240909⟩), (⟨false, 8241708113627151⟩, ⟨false, 3045389898820287⟩), (⟨false, 7411947185445708⟩, ⟨false, 2446405974240190⟩), (⟨false, 6619684401568017⟩, ⟨false, 1965774124157441⟩), (⟨false, 5877399185187612⟩, ⟨false, 1580003375321239⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G1B1_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B1.c
      ⟨⟨false, 3492758708274151755⟩, ⟨false, 3492758708274151755⟩⟩ ⟨⟨false, 11988933176943863326⟩, ⟨false, 11988933176943863326⟩⟩ ⟨⟨false, 133090250206558682⟩, ⟨false, 133090250206558682⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS02G1B1.highPanels =
      [some ⟨⟨7, 20⟩, ⟨333, 512⟩, [⟨false, 21546044250557139⟩, ⟨false, 17227421846210405⟩, ⟨false, 13786713620409772⟩, ⟨false, 11043187323616502⟩, ⟨false, 8853740714119797⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G1B1_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B1.c
      ⟨⟨false, 3492758708274151755⟩, ⟨false, 3492758708274151755⟩⟩ ⟨⟨false, 11988933176943863326⟩, ⟨false, 11988933176943863326⟩⟩ ⟨⟨false, 133090250206558682⟩, ⟨false, 133090250206558682⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS02G1B1.highPanels =
      [some ⟨⟨333, 512⟩, ⟨1023, 1024⟩, [⟨false, 24335592547703780⟩, ⟨false, 22284255881610917⟩, ⟨false, 20480218910454912⟩, ⟨false, 18888409370616719⟩, ⟨false, 17479185489155369⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G1B1_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2284, 3125⟩ ⟨5409, 6250⟩ supTailN10To14AS02G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 8138267498615950⟩, ⟨false, 132840841303816688⟩), (⟨false, 8749220454051517⟩, ⟨false, 131288747849865486⟩), (⟨false, 9329381330746579⟩, ⟨false, 129771741104272614⟩), (⟨false, 9880077692678912⟩, ⟨false, 128288907087797669⟩), (⟨false, 10402583050180985⟩, ⟨false, 126839235094827803⟩)]⟩,
      some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 37679882141716789⟩, ⟨false, 58505389289106367⟩), (⟨false, 37376516180861309⟩, ⟨false, 53605861801340728⟩), (⟨false, 36818811326569556⟩, ⟨false, 49189984373440814⟩), (⟨false, 36066428364055049⟩, ⟨false, 45202906607618632⟩), (⟨false, 35168229216334491⟩, ⟨false, 41596677211684466⟩)]⟩,
      some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 9088876542534502⟩, ⟨false, 3792074175240909⟩), (⟨false, 8241708113627151⟩, ⟨false, 3045389898820287⟩), (⟨false, 7411947185445708⟩, ⟨false, 2446405974240190⟩), (⟨false, 6619684401568017⟩, ⟨false, 1965774124157441⟩), (⟨false, 5877399185187612⟩, ⟨false, 1580003375321239⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨333, 512⟩, [⟨false, 21546044250557139⟩, ⟨false, 17227421846210405⟩, ⟨false, 13786713620409772⟩, ⟨false, 11043187323616502⟩, ⟨false, 8853740714119797⟩]⟩,
      some ⟨⟨333, 512⟩, ⟨1023, 1024⟩, [⟨false, 24335592547703780⟩, ⟨false, 22284255881610917⟩, ⟨false, 20480218910454912⟩, ⟨false, 18888409370616719⟩, ⟨false, 17479185489155369⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS02G1B1_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3810899308823085708⟩ ⟨2284, 3125⟩ ⟨5409, 6250⟩ supTailN10To14AS02G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS02G1B1_bds supTailN10To14ASl01_a0_eq supTailN10To14ASl01_endN_eq supTailN10To14ASl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B1.c ⟨⟨false, 3492758708274151755⟩, ⟨false, 3492758708274151755⟩⟩ ⟨⟨false, 11988933176943863326⟩, ⟨false, 11988933176943863326⟩⟩ ⟨⟨false, 133090250206558682⟩, ⟨false, 133090250206558682⟩⟩ ⟨⟨false, 391717514947503161⟩, ⟨false, 391717514947503161⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS02G1B1.lowPanels)) (congrArg₂ List.append supTailN10To14AS02G1B1_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B1.c ⟨⟨false, 3492758708274151755⟩, ⟨false, 3492758708274151755⟩⟩ ⟨⟨false, 11988933176943863326⟩, ⟨false, 11988933176943863326⟩⟩ ⟨⟨false, 133090250206558682⟩, ⟨false, 133090250206558682⟩⟩ ⟨⟨false, 391717514947503161⟩, ⟨false, 391717514947503161⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS02G1B1.lowPanels)) (congrArg₂ List.append supTailN10To14AS02G1B1_low1 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B1.c ⟨⟨false, 3492758708274151755⟩, ⟨false, 3492758708274151755⟩⟩ ⟨⟨false, 11988933176943863326⟩, ⟨false, 11988933176943863326⟩⟩ ⟨⟨false, 133090250206558682⟩, ⟨false, 133090250206558682⟩⟩ ⟨⟨false, 391717514947503161⟩, ⟨false, 391717514947503161⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supTailN10To14AS02G1B1.lowPanels)) (congrArg₂ List.append supTailN10To14AS02G1B1_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B1.c ⟨⟨false, 3492758708274151755⟩, ⟨false, 3492758708274151755⟩⟩ ⟨⟨false, 11988933176943863326⟩, ⟨false, 11988933176943863326⟩⟩ ⟨⟨false, 133090250206558682⟩, ⟨false, 133090250206558682⟩⟩ ⟨⟨false, 391717514947503161⟩, ⟨false, 391717514947503161⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supTailN10To14AS02G1B1.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B1.c ⟨⟨false, 3492758708274151755⟩, ⟨false, 3492758708274151755⟩⟩ ⟨⟨false, 11988933176943863326⟩, ⟨false, 11988933176943863326⟩⟩ ⟨⟨false, 133090250206558682⟩, ⟨false, 133090250206558682⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS02G1B1.highPanels)) (congrArg₂ List.append supTailN10To14AS02G1B1_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B1.c ⟨⟨false, 3492758708274151755⟩, ⟨false, 3492758708274151755⟩⟩ ⟨⟨false, 11988933176943863326⟩, ⟨false, 11988933176943863326⟩⟩ ⟨⟨false, 133090250206558682⟩, ⟨false, 133090250206558682⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS02G1B1.highPanels)) (congrArg₂ List.append supTailN10To14AS02G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G1B1.c ⟨⟨false, 3492758708274151755⟩, ⟨false, 3492758708274151755⟩⟩ ⟨⟨false, 11988933176943863326⟩, ⟨false, 11988933176943863326⟩⟩ ⟨⟨false, 133090250206558682⟩, ⟨false, 133090250206558682⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS02G1B1.highPanels))) = []))))))
    supTailN10To14AS02G1B1_fin

private theorem supTailN10To14AS02G1_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3810899308823085708⟩ supTailN10To14AS02G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS02G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS02G1B0, supTailN10To14AS02G1B1] at hsc
  cases hsc with
  | head => exact supTailN10To14AS02G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supTailN10To14AS02G1B1_ok
    | tail _ hsc =>
      nomatch hsc

private theorem supTailN10To14AS02G2_head :
    checkSupportHGroupHeader ⟨693, 320⟩ supTailN10To14AS02G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS02G2B0_bds :
    computeSubcellBounds ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩ ⟨false, 3810899308823085708⟩
      ⟨5409, 6250⟩ ⟨11659, 12500⟩ supTailN10To14AS02G2B0 =
      some (⟨⟨false, 3488193844716527337⟩, ⟨false, 3488193844716527337⟩⟩, ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩, ⟨⟨false, 126211125660368479⟩, ⟨false, 126211125660368479⟩⟩, ⟨⟨false, 381459723816913416⟩, ⟨false, 381459723816913416⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G2B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G2B0.c
      ⟨⟨false, 3488193844716527337⟩, ⟨false, 3488193844716527337⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 126211125660368479⟩, ⟨false, 126211125660368479⟩⟩ ⟨⟨false, 381459723816913416⟩, ⟨false, 381459723816913416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS02G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 31063967023273639⟩, ⟨false, 178600767191903635⟩), (⟨false, 32111895478409374⟩, ⟨false, 173751854330080048⟩), (⟨false, 32956229139771089⟩, ⟨false, 169193789233744266⟩), (⟨false, 33623257018676919⟩, ⟨false, 164903566063193286⟩), (⟨false, 34136836886169953⟩, ⟨false, 160860780545532556⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G2B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G2B0.c
      ⟨⟨false, 3488193844716527337⟩, ⟨false, 3488193844716527337⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 126211125660368479⟩, ⟨false, 126211125660368479⟩⟩ ⟨⟨false, 381459723816913416⟩, ⟨false, 381459723816913416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS02G2B0.lowPanels =
      [some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 24345551971224408⟩, ⟨false, 14729554435658157⟩), (⟨false, 22784759255228533⟩, ⟨false, 12392519170621536⟩), (⟨false, 21174393180840063⟩, ⟨false, 10439205385253694⟩), (⟨false, 19569019177177930⟩, ⟨false, 8804442360235732⟩), (⟨false, 18006306138385439⟩, ⟨false, 7434490719242149⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G2B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G2B0.c
      ⟨⟨false, 3488193844716527337⟩, ⟨false, 3488193844716527337⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 126211125660368479⟩, ⟨false, 126211125660368479⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS02G2B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨3701, 4608⟩, [⟨false, 32648006798265911⟩, ⟨false, 26908099385994440⟩, ⟨false, 22248528259144392⟩, ⟨false, 18456923852444460⟩, ⟨false, 15363861097605972⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G2B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G2B0.c
      ⟨⟨false, 3488193844716527337⟩, ⟨false, 3488193844716527337⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 126211125660368479⟩, ⟨false, 126211125660368479⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS02G2B0.highPanels =
      [some ⟨⟨3701, 4608⟩, ⟨1023, 1024⟩, [⟨false, 14690370837449717⟩, ⟨false, 14119233953705359⟩, ⟨false, 13578566664240488⟩, ⟨false, 13066303007504562⟩, ⟨false, 12582810242262318⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G2B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5409, 6250⟩ ⟨11659, 12500⟩ supTailN10To14AS02G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 31063967023273639⟩, ⟨false, 178600767191903635⟩), (⟨false, 32111895478409374⟩, ⟨false, 173751854330080048⟩), (⟨false, 32956229139771089⟩, ⟨false, 169193789233744266⟩), (⟨false, 33623257018676919⟩, ⟨false, 164903566063193286⟩), (⟨false, 34136836886169953⟩, ⟨false, 160860780545532556⟩)]⟩,
      some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 24345551971224408⟩, ⟨false, 14729554435658157⟩), (⟨false, 22784759255228533⟩, ⟨false, 12392519170621536⟩), (⟨false, 21174393180840063⟩, ⟨false, 10439205385253694⟩), (⟨false, 19569019177177930⟩, ⟨false, 8804442360235732⟩), (⟨false, 18006306138385439⟩, ⟨false, 7434490719242149⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨3701, 4608⟩, [⟨false, 32648006798265911⟩, ⟨false, 26908099385994440⟩, ⟨false, 22248528259144392⟩, ⟨false, 18456923852444460⟩, ⟨false, 15363861097605972⟩]⟩,
      some ⟨⟨3701, 4608⟩, ⟨1023, 1024⟩, [⟨false, 14690370837449717⟩, ⟨false, 14119233953705359⟩, ⟨false, 13578566664240488⟩, ⟨false, 13066303007504562⟩, ⟨false, 12582810242262318⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS02G2B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3810899308823085708⟩ ⟨5409, 6250⟩ ⟨11659, 12500⟩ supTailN10To14AS02G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS02G2B0_bds supTailN10To14ASl01_a0_eq supTailN10To14ASl01_endN_eq supTailN10To14ASl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G2B0.c ⟨⟨false, 3488193844716527337⟩, ⟨false, 3488193844716527337⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 126211125660368479⟩, ⟨false, 126211125660368479⟩⟩ ⟨⟨false, 381459723816913416⟩, ⟨false, 381459723816913416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS02G2B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS02G2B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G2B0.c ⟨⟨false, 3488193844716527337⟩, ⟨false, 3488193844716527337⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 126211125660368479⟩, ⟨false, 126211125660368479⟩⟩ ⟨⟨false, 381459723816913416⟩, ⟨false, 381459723816913416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS02G2B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS02G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G2B0.c ⟨⟨false, 3488193844716527337⟩, ⟨false, 3488193844716527337⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 126211125660368479⟩, ⟨false, 126211125660368479⟩⟩ ⟨⟨false, 381459723816913416⟩, ⟨false, 381459723816913416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS02G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G2B0.c ⟨⟨false, 3488193844716527337⟩, ⟨false, 3488193844716527337⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 126211125660368479⟩, ⟨false, 126211125660368479⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS02G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS02G2B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G2B0.c ⟨⟨false, 3488193844716527337⟩, ⟨false, 3488193844716527337⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 126211125660368479⟩, ⟨false, 126211125660368479⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS02G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS02G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G2B0.c ⟨⟨false, 3488193844716527337⟩, ⟨false, 3488193844716527337⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 126211125660368479⟩, ⟨false, 126211125660368479⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS02G2B0.highPanels))) = []))))))
    supTailN10To14AS02G2B0_fin

private theorem supTailN10To14AS02G2_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3810899308823085708⟩ supTailN10To14AS02G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS02G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS02G2B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS02G2B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS02G3_head :
    checkSupportHGroupHeader ⟨693, 320⟩ supTailN10To14AS02G3 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS02G3B0_bds :
    computeSubcellBounds ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩ ⟨false, 3810899308823085708⟩
      ⟨11659, 12500⟩ ⟨24159, 25000⟩ supTailN10To14AS02G3B0 =
      some (⟨⟨false, 3483619528156125105⟩, ⟨false, 3483619528156125105⟩⟩, ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩, ⟨⟨false, 122336662334100132⟩, ⟨false, 122336662334100132⟩⟩, ⟨⟨false, 375559008421859731⟩, ⟨false, 375559008421859731⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G3B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G3B0.c
      ⟨⟨false, 3483619528156125105⟩, ⟨false, 3483619528156125105⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 122336662334100132⟩, ⟨false, 122336662334100132⟩⟩ ⟨⟨false, 375559008421859731⟩, ⟨false, 375559008421859731⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS02G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1471, 5120⟩, [(⟨false, 41706767146985301⟩, ⟨false, 187014374330731426⟩), (⟨false, 42425589436877448⟩, ⟨false, 181028902898546927⟩), (⟨false, 42881156373248396⟩, ⟨false, 175492284638184383⟩), (⟨false, 43122989381652987⟩, ⟨false, 170359482155178081⟩), (⟨false, 43192396270129522⟩, ⟨false, 165591140542110610⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G3B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G3B0.c
      ⟨⟨false, 3483619528156125105⟩, ⟨false, 3483619528156125105⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 122336662334100132⟩, ⟨false, 122336662334100132⟩⟩ ⟨⟨false, 375559008421859731⟩, ⟨false, 375559008421859731⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS02G3B0.lowPanels =
      [some ⟨⟨1471, 5120⟩, ⟨7, 20⟩, [(⟨false, 13969636684057981⟩, ⟨false, 6395288508705012⟩), (⟨false, 12834193263422257⟩, ⟨false, 5203612943836688⟩), (⟨false, 11708051213100395⟩, ⟨false, 4237216183190623⟩), (⟨false, 10621513496153419⟩, ⟨false, 3452945172965056⟩), (⟨false, 9594463954167666⟩, ⟨false, 2816010326665066⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G3B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G3B0.c
      ⟨⟨false, 3483619528156125105⟩, ⟨false, 3483619528156125105⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 122336662334100132⟩, ⟨false, 122336662334100132⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS02G3B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨1853, 2304⟩, [⟨false, 32474004484775307⟩, ⟨false, 26750382506628953⟩, ⟨false, 22106757431266099⟩, ⟨false, 18330278235538838⟩, ⟨false, 15251248552672855⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G3B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G3B0.c
      ⟨⟨false, 3483619528156125105⟩, ⟨false, 3483619528156125105⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 122336662334100132⟩, ⟨false, 122336662334100132⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS02G3B0.highPanels =
      [some ⟨⟨1853, 2304⟩, ⟨1023, 1024⟩, [⟨false, 14481518237970726⟩, ⟨false, 13914005255631194⟩, ⟨false, 13376966031878915⟩, ⟨false, 12868239977708994⟩, ⟨false, 12388045084668120⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G3B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨11659, 12500⟩ ⟨24159, 25000⟩ supTailN10To14AS02G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1471, 5120⟩, [(⟨false, 41706767146985301⟩, ⟨false, 187014374330731426⟩), (⟨false, 42425589436877448⟩, ⟨false, 181028902898546927⟩), (⟨false, 42881156373248396⟩, ⟨false, 175492284638184383⟩), (⟨false, 43122989381652987⟩, ⟨false, 170359482155178081⟩), (⟨false, 43192396270129522⟩, ⟨false, 165591140542110610⟩)]⟩,
      some ⟨⟨1471, 5120⟩, ⟨7, 20⟩, [(⟨false, 13969636684057981⟩, ⟨false, 6395288508705012⟩), (⟨false, 12834193263422257⟩, ⟨false, 5203612943836688⟩), (⟨false, 11708051213100395⟩, ⟨false, 4237216183190623⟩), (⟨false, 10621513496153419⟩, ⟨false, 3452945172965056⟩), (⟨false, 9594463954167666⟩, ⟨false, 2816010326665066⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨1853, 2304⟩, [⟨false, 32474004484775307⟩, ⟨false, 26750382506628953⟩, ⟨false, 22106757431266099⟩, ⟨false, 18330278235538838⟩, ⟨false, 15251248552672855⟩]⟩,
      some ⟨⟨1853, 2304⟩, ⟨1023, 1024⟩, [⟨false, 14481518237970726⟩, ⟨false, 13914005255631194⟩, ⟨false, 13376966031878915⟩, ⟨false, 12868239977708994⟩, ⟨false, 12388045084668120⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS02G3B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3810899308823085708⟩ ⟨11659, 12500⟩ ⟨24159, 25000⟩ supTailN10To14AS02G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS02G3B0_bds supTailN10To14ASl01_a0_eq supTailN10To14ASl01_endN_eq supTailN10To14ASl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G3B0.c ⟨⟨false, 3483619528156125105⟩, ⟨false, 3483619528156125105⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 122336662334100132⟩, ⟨false, 122336662334100132⟩⟩ ⟨⟨false, 375559008421859731⟩, ⟨false, 375559008421859731⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS02G3B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS02G3B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G3B0.c ⟨⟨false, 3483619528156125105⟩, ⟨false, 3483619528156125105⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 122336662334100132⟩, ⟨false, 122336662334100132⟩⟩ ⟨⟨false, 375559008421859731⟩, ⟨false, 375559008421859731⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS02G3B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS02G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G3B0.c ⟨⟨false, 3483619528156125105⟩, ⟨false, 3483619528156125105⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 122336662334100132⟩, ⟨false, 122336662334100132⟩⟩ ⟨⟨false, 375559008421859731⟩, ⟨false, 375559008421859731⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS02G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G3B0.c ⟨⟨false, 3483619528156125105⟩, ⟨false, 3483619528156125105⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 122336662334100132⟩, ⟨false, 122336662334100132⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS02G3B0.highPanels)) (congrArg₂ List.append supTailN10To14AS02G3B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G3B0.c ⟨⟨false, 3483619528156125105⟩, ⟨false, 3483619528156125105⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 122336662334100132⟩, ⟨false, 122336662334100132⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS02G3B0.highPanels)) (congrArg₂ List.append supTailN10To14AS02G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G3B0.c ⟨⟨false, 3483619528156125105⟩, ⟨false, 3483619528156125105⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 122336662334100132⟩, ⟨false, 122336662334100132⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS02G3B0.highPanels))) = []))))))
    supTailN10To14AS02G3B0_fin

private theorem supTailN10To14AS02G3_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3810899308823085708⟩ supTailN10To14AS02G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS02G3_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS02G3B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS02G3B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS02G4_head :
    checkSupportHGroupHeader ⟨693, 320⟩ supTailN10To14AS02G4 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS02G4B0_bds :
    computeSubcellBounds ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩ ⟨false, 3810899308823085708⟩
      ⟨24159, 25000⟩ ⟨1, 1⟩ supTailN10To14AS02G4B0 =
      some (⟨⟨false, 3500151538388013650⟩, ⟨false, 3500151538388013650⟩⟩, ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩, ⟨⟨false, 120290705407672647⟩, ⟨false, 120290705407672647⟩⟩, ⟨⟨false, 372405345113134664⟩, ⟨false, 372405345113134664⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G4B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G4B0.c
      ⟨⟨false, 3500151538388013650⟩, ⟨false, 3500151538388013650⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 120290705407672647⟩, ⟨false, 120290705407672647⟩⟩ ⟨⟨false, 372405345113134664⟩, ⟨false, 372405345113134664⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS02G4B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 29665661387894652⟩, ⟨false, 179822674113664987⟩), (⟨false, 30702429320152051⟩, ⟨false, 175015389020896542⟩), (⟨false, 31545209682205076⟩, ⟨false, 170491168739405784⟩), (⟨false, 32218521547709208⟩, ⟨false, 166227980668368170⟩), (⟨false, 32744505020892980⟩, ⟨false, 162206305768878740⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G4B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G4B0.c
      ⟨⟨false, 3500151538388013650⟩, ⟨false, 3500151538388013650⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 120290705407672647⟩, ⟨false, 120290705407672647⟩⟩ ⟨⟨false, 372405345113134664⟩, ⟨false, 372405345113134664⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS02G4B0.lowPanels =
      [some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 23624265999039305⟩, ⟨false, 15362528988385378⟩), (⟨false, 22171943661862756⟩, ⟨false, 12975266691061062⟩), (⟨false, 20665866093660577⟩, ⟨false, 10971974095113500⟩), (⟨false, 19158675042831114⟩, ⟨false, 9288760626129535⟩), (⟨false, 17689212782033386⟩, ⟨false, 7872715956237699⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G4B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G4B0.c
      ⟨⟨false, 3500151538388013650⟩, ⟨false, 3500151538388013650⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 120290705407672647⟩, ⟨false, 120290705407672647⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS02G4B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨7787, 9216⟩, [⟨false, 37075809750029073⟩, ⟨false, 31014342934146162⟩, ⟨false, 26059093145851418⟩, ⟨false, 21995237698557890⟩, ⟨false, 18651562199060716⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G4B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G4B0.c
      ⟨⟨false, 3500151538388013650⟩, ⟨false, 3500151538388013650⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 120290705407672647⟩, ⟨false, 120290705407672647⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS02G4B0.highPanels =
      [some ⟨⟨7787, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10130803147514546⟩, ⟨false, 9825966131854414⟩, ⟨false, 9532803795610680⟩, ⟨false, 9250818998970692⟩, ⟨false, 8981200806400725⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS02G4B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨24159, 25000⟩ ⟨1, 1⟩ supTailN10To14AS02G4B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 29665661387894652⟩, ⟨false, 179822674113664987⟩), (⟨false, 30702429320152051⟩, ⟨false, 175015389020896542⟩), (⟨false, 31545209682205076⟩, ⟨false, 170491168739405784⟩), (⟨false, 32218521547709208⟩, ⟨false, 166227980668368170⟩), (⟨false, 32744505020892980⟩, ⟨false, 162206305768878740⟩)]⟩,
      some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 23624265999039305⟩, ⟨false, 15362528988385378⟩), (⟨false, 22171943661862756⟩, ⟨false, 12975266691061062⟩), (⟨false, 20665866093660577⟩, ⟨false, 10971974095113500⟩), (⟨false, 19158675042831114⟩, ⟨false, 9288760626129535⟩), (⟨false, 17689212782033386⟩, ⟨false, 7872715956237699⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨7787, 9216⟩, [⟨false, 37075809750029073⟩, ⟨false, 31014342934146162⟩, ⟨false, 26059093145851418⟩, ⟨false, 21995237698557890⟩, ⟨false, 18651562199060716⟩]⟩,
      some ⟨⟨7787, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10130803147514546⟩, ⟨false, 9825966131854414⟩, ⟨false, 9532803795610680⟩, ⟨false, 9250818998970692⟩, ⟨false, 8981200806400725⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS02G4B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3810899308823085708⟩ ⟨24159, 25000⟩ ⟨1, 1⟩ supTailN10To14AS02G4B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS02G4B0_bds supTailN10To14ASl01_a0_eq supTailN10To14ASl01_endN_eq supTailN10To14ASl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G4B0.c ⟨⟨false, 3500151538388013650⟩, ⟨false, 3500151538388013650⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 120290705407672647⟩, ⟨false, 120290705407672647⟩⟩ ⟨⟨false, 372405345113134664⟩, ⟨false, 372405345113134664⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS02G4B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS02G4B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G4B0.c ⟨⟨false, 3500151538388013650⟩, ⟨false, 3500151538388013650⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 120290705407672647⟩, ⟨false, 120290705407672647⟩⟩ ⟨⟨false, 372405345113134664⟩, ⟨false, 372405345113134664⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS02G4B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS02G4B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G4B0.c ⟨⟨false, 3500151538388013650⟩, ⟨false, 3500151538388013650⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 120290705407672647⟩, ⟨false, 120290705407672647⟩⟩ ⟨⟨false, 372405345113134664⟩, ⟨false, 372405345113134664⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS02G4B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G4B0.c ⟨⟨false, 3500151538388013650⟩, ⟨false, 3500151538388013650⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 120290705407672647⟩, ⟨false, 120290705407672647⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS02G4B0.highPanels)) (congrArg₂ List.append supTailN10To14AS02G4B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G4B0.c ⟨⟨false, 3500151538388013650⟩, ⟨false, 3500151538388013650⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 120290705407672647⟩, ⟨false, 120290705407672647⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS02G4B0.highPanels)) (congrArg₂ List.append supTailN10To14AS02G4B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ supTailN10To14AS02G4B0.c ⟨⟨false, 3500151538388013650⟩, ⟨false, 3500151538388013650⟩⟩ ⟨⟨false, 12394899749996383447⟩, ⟨false, 12394899749996383447⟩⟩ ⟨⟨false, 120290705407672647⟩, ⟨false, 120290705407672647⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS02G4B0.highPanels))) = []))))))
    supTailN10To14AS02G4B0_fin

private theorem supTailN10To14AS02G4_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨1293, 640⟩ ⟨693, 320⟩ ⟨1093, 160⟩ ⟨139666803, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3810899308823085708⟩ supTailN10To14AS02G4 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS02G4_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS02G4B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS02G4B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN10To14AStrip02_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip02 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN10To14AStrip02_head supTailN10To14AStrip02_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN10To14AS02G0, supTailN10To14AS02G1, supTailN10To14AS02G2, supTailN10To14AS02G3, supTailN10To14AS02G4] at hgrp
  cases hgrp with
  | head => exact supTailN10To14AS02G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN10To14AS02G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN10To14AS02G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supTailN10To14AS02G3_ok
        | tail _ hgrp =>
          cases hgrp with
          | head => exact supTailN10To14AS02G4_ok
          | tail _ hgrp =>
            nomatch hgrp

end BerryEsseen
