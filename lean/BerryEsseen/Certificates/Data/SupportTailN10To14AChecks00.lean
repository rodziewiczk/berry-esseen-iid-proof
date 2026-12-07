module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN10To14AData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `10 ≤ n ≤ 14` on `[15/8, 21/5]` (`R = 2r + 5/2`) — Kernel Verification (Slice 00)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN10To14ASl00_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14ASl00_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14ASl00_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip00_dbase :
    computeStripDBaseHi supTailN10To14AStrip00.rhoLo supTailN10To14AStrip00.rhoHi supTailN10To14AStrip00.R
      supTailN10To14AStrip00.bRhoHiHi supTailN10To14AStrip00.bRhoLoHi supTailN10To14AStrip00.sRhoLo = some ⟨false, 3526952230019254091⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip00_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip00 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS00G0_head :
    checkSupportHGroupHeader ⟨2493, 1280⟩ supTailN10To14AS00G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS00G0B0_bds :
    computeSubcellBounds ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ ⟨18581133, 25000000⟩ ⟨false, 3526952230019254091⟩
      ⟨51343, 100000⟩ ⟨151343, 200000⟩ supTailN10To14AS00G0B0 =
      some (⟨⟨false, 3117927770565499516⟩, ⟨false, 3117927770565499516⟩⟩, ⟨⟨false, 8909196121606888693⟩, ⟨false, 8909196121606888693⟩⟩, ⟨⟨false, 103793400163203718⟩, ⟨false, 103793400163203718⟩⟩, ⟨⟨false, 345927222236732025⟩, ⟨false, 345927222236732025⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS00G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G0B0.c
      ⟨⟨false, 3117927770565499516⟩, ⟨false, 3117927770565499516⟩⟩ ⟨⟨false, 8909196121606888693⟩, ⟨false, 8909196121606888693⟩⟩ ⟨⟨false, 103793400163203718⟩, ⟨false, 103793400163203718⟩⟩ ⟨⟨false, 345927222236732025⟩, ⟨false, 345927222236732025⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 55881292739369876⟩, ⟨false, 176663946959773579⟩), (⟨false, 55975891078883599⟩, ⟨false, 170025198893147380⟩), (⟨false, 55859548620702570⟩, ⟨false, 164023460379705783⟩), (⟨false, 55601466250292074⟩, ⟨false, 158574047320798245⟩), (⟨false, 55253728264133208⟩, ⟨false, 153605527345189390⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS00G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G0B0.c
      ⟨⟨false, 3117927770565499516⟩, ⟨false, 3117927770565499516⟩⟩ ⟨⟨false, 8909196121606888693⟩, ⟨false, 8909196121606888693⟩⟩ ⟨⟨false, 103793400163203718⟩, ⟨false, 103793400163203718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS00G0B0.highPanels =
      [some ⟨⟨8, 25⟩, ⟨1691, 2048⟩, [⟨false, 23926940808402202⟩, ⟨false, 19332663306896552⟩, ⟨false, 15752547479679957⟩, ⟨false, 12944974825247072⟩, ⟨false, 10728451048599418⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS00G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G0B0.c
      ⟨⟨false, 3117927770565499516⟩, ⟨false, 3117927770565499516⟩⟩ ⟨⟨false, 8909196121606888693⟩, ⟨false, 8909196121606888693⟩⟩ ⟨⟨false, 103793400163203718⟩, ⟨false, 103793400163203718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS00G0B0.highPanels =
      [some ⟨⟨1691, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10950789018464930⟩, ⟨false, 10481700231818473⟩, ⟨false, 10039876381609190⟩, ⟨false, 9626744104810937⟩, ⟨false, 9238714447046122⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ ⟨18581133, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨51343, 100000⟩ ⟨151343, 200000⟩ supTailN10To14AS00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 55881292739369876⟩, ⟨false, 176663946959773579⟩), (⟨false, 55975891078883599⟩, ⟨false, 170025198893147380⟩), (⟨false, 55859548620702570⟩, ⟨false, 164023460379705783⟩), (⟨false, 55601466250292074⟩, ⟨false, 158574047320798245⟩), (⟨false, 55253728264133208⟩, ⟨false, 153605527345189390⟩)]⟩]
      [some ⟨⟨8, 25⟩, ⟨1691, 2048⟩, [⟨false, 23926940808402202⟩, ⟨false, 19332663306896552⟩, ⟨false, 15752547479679957⟩, ⟨false, 12944974825247072⟩, ⟨false, 10728451048599418⟩]⟩,
      some ⟨⟨1691, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10950789018464930⟩, ⟨false, 10481700231818473⟩, ⟨false, 10039876381609190⟩, ⟨false, 9626744104810937⟩, ⟨false, 9238714447046122⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS00G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ ⟨18581133, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3526952230019254091⟩ ⟨51343, 100000⟩ ⟨151343, 200000⟩ supTailN10To14AS00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS00G0B0_bds supTailN10To14ASl00_a0_eq supTailN10To14ASl00_endN_eq supTailN10To14ASl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G0B0.c ⟨⟨false, 3117927770565499516⟩, ⟨false, 3117927770565499516⟩⟩ ⟨⟨false, 8909196121606888693⟩, ⟨false, 8909196121606888693⟩⟩ ⟨⟨false, 103793400163203718⟩, ⟨false, 103793400163203718⟩⟩ ⟨⟨false, 345927222236732025⟩, ⟨false, 345927222236732025⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS00G0B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS00G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G0B0.c ⟨⟨false, 3117927770565499516⟩, ⟨false, 3117927770565499516⟩⟩ ⟨⟨false, 8909196121606888693⟩, ⟨false, 8909196121606888693⟩⟩ ⟨⟨false, 103793400163203718⟩, ⟨false, 103793400163203718⟩⟩ ⟨⟨false, 345927222236732025⟩, ⟨false, 345927222236732025⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS00G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G0B0.c ⟨⟨false, 3117927770565499516⟩, ⟨false, 3117927770565499516⟩⟩ ⟨⟨false, 8909196121606888693⟩, ⟨false, 8909196121606888693⟩⟩ ⟨⟨false, 103793400163203718⟩, ⟨false, 103793400163203718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS00G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G0B0.c ⟨⟨false, 3117927770565499516⟩, ⟨false, 3117927770565499516⟩⟩ ⟨⟨false, 8909196121606888693⟩, ⟨false, 8909196121606888693⟩⟩ ⟨⟨false, 103793400163203718⟩, ⟨false, 103793400163203718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS00G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS00G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G0B0.c ⟨⟨false, 3117927770565499516⟩, ⟨false, 3117927770565499516⟩⟩ ⟨⟨false, 8909196121606888693⟩, ⟨false, 8909196121606888693⟩⟩ ⟨⟨false, 103793400163203718⟩, ⟨false, 103793400163203718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS00G0B0.highPanels))) = []))))))
    supTailN10To14AS00G0B0_fin

private theorem supTailN10To14AS00G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ ⟨18581133, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3526952230019254091⟩ supTailN10To14AS00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS00G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS00G0B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS00G1_head :
    checkSupportHGroupHeader ⟨2493, 1280⟩ supTailN10To14AS00G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS00G1B0_bds :
    computeSubcellBounds ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ ⟨18581133, 25000000⟩ ⟨false, 3526952230019254091⟩
      ⟨151343, 200000⟩ ⟨351343, 400000⟩ supTailN10To14AS00G1B0 =
      some (⟨⟨false, 3258172024689637899⟩, ⟨false, 3258172024689637899⟩⟩, ⟨⟨false, 9747867373628864847⟩, ⟨false, 9747867373628864847⟩⟩, ⟨⟨false, 103146355457971923⟩, ⟨false, 103146355457971923⟩⟩, ⟨⟨false, 344847286968184879⟩, ⟨false, 344847286968184879⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS00G1B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G1B0.c
      ⟨⟨false, 3258172024689637899⟩, ⟨false, 3258172024689637899⟩⟩ ⟨⟨false, 9747867373628864847⟩, ⟨false, 9747867373628864847⟩⟩ ⟨⟨false, 103146355457971923⟩, ⟨false, 103146355457971923⟩⟩ ⟨⟨false, 344847286968184879⟩, ⟨false, 344847286968184879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS00G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨33, 100⟩, [(⟨false, 52277368173228891⟩, ⟨false, 181957685724864115⟩), (⟨false, 52052444269070734⟩, ⟨false, 175142177303999200⟩), (⟨false, 51613421106770792⟩, ⟨false, 168977430624871551⟩), (⟨false, 51028826197588824⟩, ⟨false, 163377315677713516⟩), (⟨false, 50350360201270083⟩, ⟨false, 158269124597813654⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS00G1B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G1B0.c
      ⟨⟨false, 3258172024689637899⟩, ⟨false, 3258172024689637899⟩⟩ ⟨⟨false, 9747867373628864847⟩, ⟨false, 9747867373628864847⟩⟩ ⟨⟨false, 103146355457971923⟩, ⟨false, 103146355457971923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS00G1B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨7101, 8192⟩, [⟨false, 32454792640673245⟩, ⟨false, 27134899760931880⟩, ⟨false, 22887108178489245⟩, ⟨false, 19473511344666611⟩, ⟨false, 16711372509489710⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS00G1B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G1B0.c
      ⟨⟨false, 3258172024689637899⟩, ⟨false, 3258172024689637899⟩⟩ ⟨⟨false, 9747867373628864847⟩, ⟨false, 9747867373628864847⟩⟩ ⟨⟨false, 103146355457971923⟩, ⟨false, 103146355457971923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS00G1B0.highPanels =
      [some ⟨⟨7101, 8192⟩, ⟨1023, 1024⟩, [⟨false, 8084889350277597⟩, ⟨false, 7900512169673074⟩, ⟨false, 7721576269445973⟩, ⟨false, 7547905328986393⟩, ⟨false, 7381351200236064⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS00G1B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ ⟨18581133, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨151343, 200000⟩ ⟨351343, 400000⟩ supTailN10To14AS00G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨33, 100⟩, [(⟨false, 52277368173228891⟩, ⟨false, 181957685724864115⟩), (⟨false, 52052444269070734⟩, ⟨false, 175142177303999200⟩), (⟨false, 51613421106770792⟩, ⟨false, 168977430624871551⟩), (⟨false, 51028826197588824⟩, ⟨false, 163377315677713516⟩), (⟨false, 50350360201270083⟩, ⟨false, 158269124597813654⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨7101, 8192⟩, [⟨false, 32454792640673245⟩, ⟨false, 27134899760931880⟩, ⟨false, 22887108178489245⟩, ⟨false, 19473511344666611⟩, ⟨false, 16711372509489710⟩]⟩,
      some ⟨⟨7101, 8192⟩, ⟨1023, 1024⟩, [⟨false, 8084889350277597⟩, ⟨false, 7900512169673074⟩, ⟨false, 7721576269445973⟩, ⟨false, 7547905328986393⟩, ⟨false, 7381351200236064⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS00G1B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ ⟨18581133, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3526952230019254091⟩ ⟨151343, 200000⟩ ⟨351343, 400000⟩ supTailN10To14AS00G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS00G1B0_bds supTailN10To14ASl00_a0_eq supTailN10To14ASl00_endN_eq supTailN10To14ASl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G1B0.c ⟨⟨false, 3258172024689637899⟩, ⟨false, 3258172024689637899⟩⟩ ⟨⟨false, 9747867373628864847⟩, ⟨false, 9747867373628864847⟩⟩ ⟨⟨false, 103146355457971923⟩, ⟨false, 103146355457971923⟩⟩ ⟨⟨false, 344847286968184879⟩, ⟨false, 344847286968184879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS00G1B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS00G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G1B0.c ⟨⟨false, 3258172024689637899⟩, ⟨false, 3258172024689637899⟩⟩ ⟨⟨false, 9747867373628864847⟩, ⟨false, 9747867373628864847⟩⟩ ⟨⟨false, 103146355457971923⟩, ⟨false, 103146355457971923⟩⟩ ⟨⟨false, 344847286968184879⟩, ⟨false, 344847286968184879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS00G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G1B0.c ⟨⟨false, 3258172024689637899⟩, ⟨false, 3258172024689637899⟩⟩ ⟨⟨false, 9747867373628864847⟩, ⟨false, 9747867373628864847⟩⟩ ⟨⟨false, 103146355457971923⟩, ⟨false, 103146355457971923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS00G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS00G1B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G1B0.c ⟨⟨false, 3258172024689637899⟩, ⟨false, 3258172024689637899⟩⟩ ⟨⟨false, 9747867373628864847⟩, ⟨false, 9747867373628864847⟩⟩ ⟨⟨false, 103146355457971923⟩, ⟨false, 103146355457971923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS00G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS00G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G1B0.c ⟨⟨false, 3258172024689637899⟩, ⟨false, 3258172024689637899⟩⟩ ⟨⟨false, 9747867373628864847⟩, ⟨false, 9747867373628864847⟩⟩ ⟨⟨false, 103146355457971923⟩, ⟨false, 103146355457971923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS00G1B0.highPanels))) = []))))))
    supTailN10To14AS00G1B0_fin

private theorem supTailN10To14AS00G1_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ ⟨18581133, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3526952230019254091⟩ supTailN10To14AS00G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS00G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS00G1B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS00G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS00G2_head :
    checkSupportHGroupHeader ⟨2493, 1280⟩ supTailN10To14AS00G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS00G2B0_bds :
    computeSubcellBounds ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ ⟨18581133, 25000000⟩ ⟨false, 3526952230019254091⟩
      ⟨351343, 400000⟩ ⟨1, 1⟩ supTailN10To14AS00G2B0 =
      some (⟨⟨false, 3322982983961921840⟩, ⟨false, 3322982983961921840⟩⟩, ⟨⟨false, 9818741796212032917⟩, ⟨false, 9818741796212032917⟩⟩, ⟨⟨false, 96776646480155527⟩, ⟨false, 96776646480155527⟩⟩, ⟨⟨false, 334029754469127843⟩, ⟨false, 334029754469127843⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS00G2B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G2B0.c
      ⟨⟨false, 3322982983961921840⟩, ⟨false, 3322982983961921840⟩⟩ ⟨⟨false, 9818741796212032917⟩, ⟨false, 9818741796212032917⟩⟩ ⟨⟨false, 96776646480155527⟩, ⟨false, 96776646480155527⟩⟩ ⟨⟨false, 334029754469127843⟩, ⟨false, 334029754469127843⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS00G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 50072389967357108⟩, ⟨false, 188074776204963573⟩), (⟨false, 49491247891496668⟩, ⟨false, 180948507926146582⟩), (⟨false, 48723210900346494⟩, ⟨false, 174515806113257455⟩), (⟨false, 47836094280524390⟩, ⟨false, 168682367646662897⟩), (⟨false, 46880215521128155⟩, ⟨false, 163369082550957068⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS00G2B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G2B0.c
      ⟨⟨false, 3322982983961921840⟩, ⟨false, 3322982983961921840⟩⟩ ⟨⟨false, 9818741796212032917⟩, ⟨false, 9818741796212032917⟩⟩ ⟨⟨false, 96776646480155527⟩, ⟨false, 96776646480155527⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS00G2B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨7131, 8192⟩, [⟨false, 30018294114893048⟩, ⟨false, 24898095542241756⟩, ⟨false, 20803496089137730⟩, ⟨false, 17511409262507714⟩, ⟨false, 14849330985634878⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS00G2B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G2B0.c
      ⟨⟨false, 3322982983961921840⟩, ⟨false, 3322982983961921840⟩⟩ ⟨⟨false, 9818741796212032917⟩, ⟨false, 9818741796212032917⟩⟩ ⟨⟨false, 96776646480155527⟩, ⟨false, 96776646480155527⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS00G2B0.highPanels =
      [some ⟨⟨7131, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7343636440465029⟩, ⟨false, 7147955368819330⟩, ⟨false, 6958703501614107⟩, ⟨false, 6775649785052330⟩, ⟨false, 6598672284567426⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS00G2B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ ⟨18581133, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨351343, 400000⟩ ⟨1, 1⟩ supTailN10To14AS00G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 50072389967357108⟩, ⟨false, 188074776204963573⟩), (⟨false, 49491247891496668⟩, ⟨false, 180948507926146582⟩), (⟨false, 48723210900346494⟩, ⟨false, 174515806113257455⟩), (⟨false, 47836094280524390⟩, ⟨false, 168682367646662897⟩), (⟨false, 46880215521128155⟩, ⟨false, 163369082550957068⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨7131, 8192⟩, [⟨false, 30018294114893048⟩, ⟨false, 24898095542241756⟩, ⟨false, 20803496089137730⟩, ⟨false, 17511409262507714⟩, ⟨false, 14849330985634878⟩]⟩,
      some ⟨⟨7131, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7343636440465029⟩, ⟨false, 7147955368819330⟩, ⟨false, 6958703501614107⟩, ⟨false, 6775649785052330⟩, ⟨false, 6598672284567426⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS00G2B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ ⟨18581133, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3526952230019254091⟩ ⟨351343, 400000⟩ ⟨1, 1⟩ supTailN10To14AS00G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS00G2B0_bds supTailN10To14ASl00_a0_eq supTailN10To14ASl00_endN_eq supTailN10To14ASl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G2B0.c ⟨⟨false, 3322982983961921840⟩, ⟨false, 3322982983961921840⟩⟩ ⟨⟨false, 9818741796212032917⟩, ⟨false, 9818741796212032917⟩⟩ ⟨⟨false, 96776646480155527⟩, ⟨false, 96776646480155527⟩⟩ ⟨⟨false, 334029754469127843⟩, ⟨false, 334029754469127843⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS00G2B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS00G2B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G2B0.c ⟨⟨false, 3322982983961921840⟩, ⟨false, 3322982983961921840⟩⟩ ⟨⟨false, 9818741796212032917⟩, ⟨false, 9818741796212032917⟩⟩ ⟨⟨false, 96776646480155527⟩, ⟨false, 96776646480155527⟩⟩ ⟨⟨false, 334029754469127843⟩, ⟨false, 334029754469127843⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS00G2B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G2B0.c ⟨⟨false, 3322982983961921840⟩, ⟨false, 3322982983961921840⟩⟩ ⟨⟨false, 9818741796212032917⟩, ⟨false, 9818741796212032917⟩⟩ ⟨⟨false, 96776646480155527⟩, ⟨false, 96776646480155527⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS00G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS00G2B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G2B0.c ⟨⟨false, 3322982983961921840⟩, ⟨false, 3322982983961921840⟩⟩ ⟨⟨false, 9818741796212032917⟩, ⟨false, 9818741796212032917⟩⟩ ⟨⟨false, 96776646480155527⟩, ⟨false, 96776646480155527⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS00G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS00G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ supTailN10To14AS00G2B0.c ⟨⟨false, 3322982983961921840⟩, ⟨false, 3322982983961921840⟩⟩ ⟨⟨false, 9818741796212032917⟩, ⟨false, 9818741796212032917⟩⟩ ⟨⟨false, 96776646480155527⟩, ⟨false, 96776646480155527⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS00G2B0.highPanels))) = []))))))
    supTailN10To14AS00G2B0_fin

private theorem supTailN10To14AS00G2_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨15, 8⟩ ⟨2493, 1280⟩ ⟨4093, 640⟩ ⟨18581133, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3526952230019254091⟩ supTailN10To14AS00G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS00G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS00G2B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS00G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN10To14AStrip00_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip00 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN10To14AStrip00_head supTailN10To14AStrip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN10To14AS00G0, supTailN10To14AS00G1, supTailN10To14AS00G2] at hgrp
  cases hgrp with
  | head => exact supTailN10To14AS00G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN10To14AS00G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN10To14AS00G2_ok
      | tail _ hgrp =>
        nomatch hgrp

private theorem supTailN10To14AStrip01_dbase :
    computeStripDBaseHi supTailN10To14AStrip01.rhoLo supTailN10To14AStrip01.rhoHi supTailN10To14AStrip01.R
      supTailN10To14AStrip01.bRhoHiHi supTailN10To14AStrip01.bRhoLoHi supTailN10To14AStrip01.sRhoLo = some ⟨false, 3611427990495262781⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip01_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip01 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS01G0_head :
    checkSupportHGroupHeader ⟨1293, 640⟩ supTailN10To14AS01G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS01G0B0_bds :
    computeSubcellBounds ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ ⟨145555611, 200000000⟩ ⟨false, 3611427990495262781⟩
      ⟨49497, 100000⟩ ⟨149497, 200000⟩ supTailN10To14AS01G0B0 =
      some (⟨⟨false, 3191053258147069544⟩, ⟨false, 3191053258147069544⟩⟩, ⟨⟨false, 9686764011868886762⟩, ⟨false, 9686764011868886762⟩⟩, ⟨⟨false, 113754976241532513⟩, ⟨false, 113754976241532513⟩⟩, ⟨⟨false, 362147150154331321⟩, ⟨false, 362147150154331321⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS01G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G0B0.c
      ⟨⟨false, 3191053258147069544⟩, ⟨false, 3191053258147069544⟩⟩ ⟨⟨false, 9686764011868886762⟩, ⟨false, 9686764011868886762⟩⟩ ⟨⟨false, 113754976241532513⟩, ⟨false, 113754976241532513⟩⟩ ⟨⟨false, 362147150154331321⟩, ⟨false, 362147150154331321⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS01G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 58361179303589085⟩, ⟨false, 178210084937960635⟩), (⟨false, 58533802435673559⟩, ⟨false, 171560304558874481⟩), (⟨false, 58471793471895999⟩, ⟨false, 165541624249793556⟩), (⟨false, 58248035644734122⟩, ⟨false, 160071267375017667⟩), (⟨false, 57917983207637717⟩, ⟨false, 155079237847745551⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS01G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G0B0.c
      ⟨⟨false, 3191053258147069544⟩, ⟨false, 3191053258147069544⟩⟩ ⟨⟨false, 9686764011868886762⟩, ⟨false, 9686764011868886762⟩⟩ ⟨⟨false, 113754976241532513⟩, ⟨false, 113754976241532513⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS01G0B0.highPanels =
      [some ⟨⟨8, 25⟩, ⟨1683, 2048⟩, [⟨false, 27388763939471235⟩, ⟨false, 22315939685366831⟩, ⟨false, 18314603811209459⟩, ⟨false, 15141175767680374⟩, ⟨false, 12609877602923460⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS01G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G0B0.c
      ⟨⟨false, 3191053258147069544⟩, ⟨false, 3191053258147069544⟩⟩ ⟨⟨false, 9686764011868886762⟩, ⟨false, 9686764011868886762⟩⟩ ⟨⟨false, 113754976241532513⟩, ⟨false, 113754976241532513⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS01G0B0.highPanels =
      [some ⟨⟨1683, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12258593415451481⟩, ⟨false, 11806666137176962⟩, ⟨false, 11378326720819092⟩, ⟨false, 10972531772450256⟩, ⟨false, 10591765361506601⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS01G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ ⟨145555611, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨49497, 100000⟩ ⟨149497, 200000⟩ supTailN10To14AS01G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 58361179303589085⟩, ⟨false, 178210084937960635⟩), (⟨false, 58533802435673559⟩, ⟨false, 171560304558874481⟩), (⟨false, 58471793471895999⟩, ⟨false, 165541624249793556⟩), (⟨false, 58248035644734122⟩, ⟨false, 160071267375017667⟩), (⟨false, 57917983207637717⟩, ⟨false, 155079237847745551⟩)]⟩]
      [some ⟨⟨8, 25⟩, ⟨1683, 2048⟩, [⟨false, 27388763939471235⟩, ⟨false, 22315939685366831⟩, ⟨false, 18314603811209459⟩, ⟨false, 15141175767680374⟩, ⟨false, 12609877602923460⟩]⟩,
      some ⟨⟨1683, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12258593415451481⟩, ⟨false, 11806666137176962⟩, ⟨false, 11378326720819092⟩, ⟨false, 10972531772450256⟩, ⟨false, 10591765361506601⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS01G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ ⟨145555611, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3611427990495262781⟩ ⟨49497, 100000⟩ ⟨149497, 200000⟩ supTailN10To14AS01G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS01G0B0_bds supTailN10To14ASl00_a0_eq supTailN10To14ASl00_endN_eq supTailN10To14ASl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G0B0.c ⟨⟨false, 3191053258147069544⟩, ⟨false, 3191053258147069544⟩⟩ ⟨⟨false, 9686764011868886762⟩, ⟨false, 9686764011868886762⟩⟩ ⟨⟨false, 113754976241532513⟩, ⟨false, 113754976241532513⟩⟩ ⟨⟨false, 362147150154331321⟩, ⟨false, 362147150154331321⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS01G0B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS01G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G0B0.c ⟨⟨false, 3191053258147069544⟩, ⟨false, 3191053258147069544⟩⟩ ⟨⟨false, 9686764011868886762⟩, ⟨false, 9686764011868886762⟩⟩ ⟨⟨false, 113754976241532513⟩, ⟨false, 113754976241532513⟩⟩ ⟨⟨false, 362147150154331321⟩, ⟨false, 362147150154331321⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS01G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G0B0.c ⟨⟨false, 3191053258147069544⟩, ⟨false, 3191053258147069544⟩⟩ ⟨⟨false, 9686764011868886762⟩, ⟨false, 9686764011868886762⟩⟩ ⟨⟨false, 113754976241532513⟩, ⟨false, 113754976241532513⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS01G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS01G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G0B0.c ⟨⟨false, 3191053258147069544⟩, ⟨false, 3191053258147069544⟩⟩ ⟨⟨false, 9686764011868886762⟩, ⟨false, 9686764011868886762⟩⟩ ⟨⟨false, 113754976241532513⟩, ⟨false, 113754976241532513⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS01G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS01G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G0B0.c ⟨⟨false, 3191053258147069544⟩, ⟨false, 3191053258147069544⟩⟩ ⟨⟨false, 9686764011868886762⟩, ⟨false, 9686764011868886762⟩⟩ ⟨⟨false, 113754976241532513⟩, ⟨false, 113754976241532513⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS01G0B0.highPanels))) = []))))))
    supTailN10To14AS01G0B0_fin

private theorem supTailN10To14AS01G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ ⟨145555611, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3611427990495262781⟩ supTailN10To14AS01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS01G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS01G0B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS01G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS01G1_head :
    checkSupportHGroupHeader ⟨1293, 640⟩ supTailN10To14AS01G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS01G1B0_bds :
    computeSubcellBounds ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ ⟨145555611, 200000000⟩ ⟨false, 3611427990495262781⟩
      ⟨149497, 200000⟩ ⟨349497, 400000⟩ supTailN10To14AS01G1B0 =
      some (⟨⟨false, 3334048629032165864⟩, ⟨false, 3334048629032165864⟩⟩, ⟨⟨false, 10567087888676759076⟩, ⟨false, 10567087888676759076⟩⟩, ⟨⟨false, 112823898359283033⟩, ⟨false, 112823898359283033⟩⟩, ⟨⟨false, 360662028292409192⟩, ⟨false, 360662028292409192⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS01G1B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G1B0.c
      ⟨⟨false, 3334048629032165864⟩, ⟨false, 3334048629032165864⟩⟩ ⟨⟨false, 10567087888676759076⟩, ⟨false, 10567087888676759076⟩⟩ ⟨⟨false, 112823898359283033⟩, ⟨false, 112823898359283033⟩⟩ ⟨⟨false, 360662028292409192⟩, ⟨false, 360662028292409192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS01G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 55672473291645766⟩, ⟨false, 187625682026194098⟩), (⟨false, 55515925980998421⟩, ⟨false, 180641122805412085⟩), (⟨false, 55116252636340407⟩, ⟨false, 174319398892503151⟩), (⟨false, 54546881380552518⟩, ⟨false, 168573345978486143⟩), (⟨false, 53864004655894885⟩, ⟨false, 163329317339054011⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS01G1B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G1B0.c
      ⟨⟨false, 3334048629032165864⟩, ⟨false, 3334048629032165864⟩⟩ ⟨⟨false, 10567087888676759076⟩, ⟨false, 10567087888676759076⟩⟩ ⟨⟨false, 112823898359283033⟩, ⟨false, 112823898359283033⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS01G1B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨7119, 8192⟩, [⟨false, 33431799111146735⟩, ⟨false, 27879909124270093⟩, ⟨false, 23413464131414097⟩, ⟨false, 19802254962681853⟩, ⟨false, 16866926807582867⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS01G1B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G1B0.c
      ⟨⟨false, 3334048629032165864⟩, ⟨false, 3334048629032165864⟩⟩ ⟨⟨false, 10567087888676759076⟩, ⟨false, 10567087888676759076⟩⟩ ⟨⟨false, 112823898359283033⟩, ⟨false, 112823898359283033⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS01G1B0.highPanels =
      [some ⟨⟨7119, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7595458654404103⟩, ⟨false, 7401084775414867⟩, ⟨false, 7212905853012943⟩, ⟨false, 7030705703843877⟩, ⟨false, 6854432596311728⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS01G1B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ ⟨145555611, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨149497, 200000⟩ ⟨349497, 400000⟩ supTailN10To14AS01G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 55672473291645766⟩, ⟨false, 187625682026194098⟩), (⟨false, 55515925980998421⟩, ⟨false, 180641122805412085⟩), (⟨false, 55116252636340407⟩, ⟨false, 174319398892503151⟩), (⟨false, 54546881380552518⟩, ⟨false, 168573345978486143⟩), (⟨false, 53864004655894885⟩, ⟨false, 163329317339054011⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨7119, 8192⟩, [⟨false, 33431799111146735⟩, ⟨false, 27879909124270093⟩, ⟨false, 23413464131414097⟩, ⟨false, 19802254962681853⟩, ⟨false, 16866926807582867⟩]⟩,
      some ⟨⟨7119, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7595458654404103⟩, ⟨false, 7401084775414867⟩, ⟨false, 7212905853012943⟩, ⟨false, 7030705703843877⟩, ⟨false, 6854432596311728⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS01G1B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ ⟨145555611, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3611427990495262781⟩ ⟨149497, 200000⟩ ⟨349497, 400000⟩ supTailN10To14AS01G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS01G1B0_bds supTailN10To14ASl00_a0_eq supTailN10To14ASl00_endN_eq supTailN10To14ASl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G1B0.c ⟨⟨false, 3334048629032165864⟩, ⟨false, 3334048629032165864⟩⟩ ⟨⟨false, 10567087888676759076⟩, ⟨false, 10567087888676759076⟩⟩ ⟨⟨false, 112823898359283033⟩, ⟨false, 112823898359283033⟩⟩ ⟨⟨false, 360662028292409192⟩, ⟨false, 360662028292409192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS01G1B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS01G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G1B0.c ⟨⟨false, 3334048629032165864⟩, ⟨false, 3334048629032165864⟩⟩ ⟨⟨false, 10567087888676759076⟩, ⟨false, 10567087888676759076⟩⟩ ⟨⟨false, 112823898359283033⟩, ⟨false, 112823898359283033⟩⟩ ⟨⟨false, 360662028292409192⟩, ⟨false, 360662028292409192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS01G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G1B0.c ⟨⟨false, 3334048629032165864⟩, ⟨false, 3334048629032165864⟩⟩ ⟨⟨false, 10567087888676759076⟩, ⟨false, 10567087888676759076⟩⟩ ⟨⟨false, 112823898359283033⟩, ⟨false, 112823898359283033⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS01G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS01G1B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G1B0.c ⟨⟨false, 3334048629032165864⟩, ⟨false, 3334048629032165864⟩⟩ ⟨⟨false, 10567087888676759076⟩, ⟨false, 10567087888676759076⟩⟩ ⟨⟨false, 112823898359283033⟩, ⟨false, 112823898359283033⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS01G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS01G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G1B0.c ⟨⟨false, 3334048629032165864⟩, ⟨false, 3334048629032165864⟩⟩ ⟨⟨false, 10567087888676759076⟩, ⟨false, 10567087888676759076⟩⟩ ⟨⟨false, 112823898359283033⟩, ⟨false, 112823898359283033⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS01G1B0.highPanels))) = []))))))
    supTailN10To14AS01G1B0_fin

private theorem supTailN10To14AS01G1_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ ⟨145555611, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3611427990495262781⟩ supTailN10To14AS01G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS01G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS01G1B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS01G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS01G2_head :
    checkSupportHGroupHeader ⟨1293, 640⟩ supTailN10To14AS01G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS01G2B0_bds :
    computeSubcellBounds ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ ⟨145555611, 200000000⟩ ⟨false, 3611427990495262781⟩
      ⟨349497, 400000⟩ ⟨1, 1⟩ supTailN10To14AS01G2B0 =
      some (⟨⟨false, 3400186265119090845⟩, ⟨false, 3400186265119090845⟩⟩, ⟨⟨false, 10653201844662643743⟩, ⟨false, 10653201844662643743⟩⟩, ⟨⟨false, 106268510588522569⟩, ⟨false, 106268510588522569⟩⟩, ⟨⟨false, 350027500519670726⟩, ⟨false, 350027500519670726⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS01G2B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G2B0.c
      ⟨⟨false, 3400186265119090845⟩, ⟨false, 3400186265119090845⟩⟩ ⟨⟨false, 10653201844662643743⟩, ⟨false, 10653201844662643743⟩⟩ ⟨⟨false, 106268510588522569⟩, ⟨false, 106268510588522569⟩⟩ ⟨⟨false, 350027500519670726⟩, ⟨false, 350027500519670726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS01G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 51330701379475711⟩, ⟨false, 189281861598278156⟩), (⟨false, 51066067766491367⟩, ⟨false, 182278216582241829⟩), (⟨false, 50566527068986359⟩, ⟨false, 175931186514178727⟩), (⟨false, 49901597344388411⟩, ⟨false, 170155059316685027⟩), (⟨false, 49124540655375887⟩, ⟨false, 164877815899043053⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS01G2B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G2B0.c
      ⟨⟨false, 3400186265119090845⟩, ⟨false, 3400186265119090845⟩⟩ ⟨⟨false, 10653201844662643743⟩, ⟨false, 10653201844662643743⟩⟩ ⟨⟨false, 106268510588522569⟩, ⟨false, 106268510588522569⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS01G2B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨7771, 9216⟩, [⟨false, 33997891352055153⟩, ⟨false, 28308191412692107⟩, ⟨false, 23717090898818768⟩, ⟨false, 19996773104599253⟩, ⟨false, 16968353594638573⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS01G2B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G2B0.c
      ⟨⟨false, 3400186265119090845⟩, ⟨false, 3400186265119090845⟩⟩ ⟨⟨false, 10653201844662643743⟩, ⟨false, 10653201844662643743⟩⟩ ⟨⟨false, 106268510588522569⟩, ⟨false, 106268510588522569⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS01G2B0.highPanels =
      [some ⟨⟨7771, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10432625105840678⟩, ⟨false, 10126633018370113⟩, ⟨false, 9832351342630854⟩, ⟨false, 9550359110777218⟩, ⟨false, 9280807522232031⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS01G2B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ ⟨145555611, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨349497, 400000⟩ ⟨1, 1⟩ supTailN10To14AS01G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 51330701379475711⟩, ⟨false, 189281861598278156⟩), (⟨false, 51066067766491367⟩, ⟨false, 182278216582241829⟩), (⟨false, 50566527068986359⟩, ⟨false, 175931186514178727⟩), (⟨false, 49901597344388411⟩, ⟨false, 170155059316685027⟩), (⟨false, 49124540655375887⟩, ⟨false, 164877815899043053⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨7771, 9216⟩, [⟨false, 33997891352055153⟩, ⟨false, 28308191412692107⟩, ⟨false, 23717090898818768⟩, ⟨false, 19996773104599253⟩, ⟨false, 16968353594638573⟩]⟩,
      some ⟨⟨7771, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10432625105840678⟩, ⟨false, 10126633018370113⟩, ⟨false, 9832351342630854⟩, ⟨false, 9550359110777218⟩, ⟨false, 9280807522232031⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS01G2B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ ⟨145555611, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3611427990495262781⟩ ⟨349497, 400000⟩ ⟨1, 1⟩ supTailN10To14AS01G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS01G2B0_bds supTailN10To14ASl00_a0_eq supTailN10To14ASl00_endN_eq supTailN10To14ASl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G2B0.c ⟨⟨false, 3400186265119090845⟩, ⟨false, 3400186265119090845⟩⟩ ⟨⟨false, 10653201844662643743⟩, ⟨false, 10653201844662643743⟩⟩ ⟨⟨false, 106268510588522569⟩, ⟨false, 106268510588522569⟩⟩ ⟨⟨false, 350027500519670726⟩, ⟨false, 350027500519670726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS01G2B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS01G2B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G2B0.c ⟨⟨false, 3400186265119090845⟩, ⟨false, 3400186265119090845⟩⟩ ⟨⟨false, 10653201844662643743⟩, ⟨false, 10653201844662643743⟩⟩ ⟨⟨false, 106268510588522569⟩, ⟨false, 106268510588522569⟩⟩ ⟨⟨false, 350027500519670726⟩, ⟨false, 350027500519670726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS01G2B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G2B0.c ⟨⟨false, 3400186265119090845⟩, ⟨false, 3400186265119090845⟩⟩ ⟨⟨false, 10653201844662643743⟩, ⟨false, 10653201844662643743⟩⟩ ⟨⟨false, 106268510588522569⟩, ⟨false, 106268510588522569⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS01G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS01G2B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G2B0.c ⟨⟨false, 3400186265119090845⟩, ⟨false, 3400186265119090845⟩⟩ ⟨⟨false, 10653201844662643743⟩, ⟨false, 10653201844662643743⟩⟩ ⟨⟨false, 106268510588522569⟩, ⟨false, 106268510588522569⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS01G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS01G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ supTailN10To14AS01G2B0.c ⟨⟨false, 3400186265119090845⟩, ⟨false, 3400186265119090845⟩⟩ ⟨⟨false, 10653201844662643743⟩, ⟨false, 10653201844662643743⟩⟩ ⟨⟨false, 106268510588522569⟩, ⟨false, 106268510588522569⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS01G2B0.highPanels))) = []))))))
    supTailN10To14AS01G2B0_fin

private theorem supTailN10To14AS01G2_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨2493, 1280⟩ ⟨1293, 640⟩ ⟨2093, 320⟩ ⟨145555611, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3611427990495262781⟩ supTailN10To14AS01G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS01G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS01G2B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS01G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN10To14AStrip01_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip01 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN10To14AStrip01_head supTailN10To14AStrip01_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN10To14AS01G0, supTailN10To14AS01G1, supTailN10To14AS01G2] at hgrp
  cases hgrp with
  | head => exact supTailN10To14AS01G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN10To14AS01G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN10To14AS01G2_ok
      | tail _ hgrp =>
        nomatch hgrp

end BerryEsseen
