module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 07)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl07_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl07_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl07_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip07_dbase :
    computeStripDBaseHi supCol3N5Strip07.rhoLo supCol3N5Strip07.rhoHi supCol3N5Strip07.R
      supCol3N5Strip07.bRhoHiHi supCol3N5Strip07.bRhoLoHi supCol3N5Strip07.sRhoLo = some ⟨false, 2466663805071609639⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip07_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip07 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S07G0_head :
    checkSupportHGroupHeader ⟨771, 640⟩ supCol3N5S07G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S07G0B0_bds :
    computeSubcellBounds ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩ ⟨false, 2466663805071609639⟩
      ⟨83009, 100000⟩ ⟨183009, 200000⟩ supCol3N5S07G0B0 =
      some (⟨⟨false, 2443885183264033259⟩, ⟨false, 2443885183264033259⟩⟩, ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩, ⟨⟨false, 15657832019188716⟩, ⟨false, 15657832019188716⟩⟩, ⟨⟨false, 134358666450826012⟩, ⟨false, 134358666450826012⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G0B0.c
      ⟨⟨false, 2443885183264033259⟩, ⟨false, 2443885183264033259⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 15657832019188716⟩, ⟨false, 15657832019188716⟩⟩ ⟨⟨false, 134358666450826012⟩, ⟨false, 134358666450826012⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S07G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29510024557911997⟩, ⟨false, 191455487039586964⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G0B0.c
      ⟨⟨false, 2443885183264033259⟩, ⟨false, 2443885183264033259⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 15657832019188716⟩, ⟨false, 15657832019188716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S07G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 7924481429717423⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G0B0.c
      ⟨⟨false, 2443885183264033259⟩, ⟨false, 2443885183264033259⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 15657832019188716⟩, ⟨false, 15657832019188716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S07G0B0.highPanels =
      [some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 20958525826350478⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨83009, 100000⟩ ⟨183009, 200000⟩ supCol3N5S07G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29510024557911997⟩, ⟨false, 191455487039586964⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 7924481429717423⟩]⟩,
      some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 20958525826350478⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S07G0B0_ok :
    checkSupportSubcellSpec [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466663805071609639⟩ ⟨83009, 100000⟩ ⟨183009, 200000⟩ supCol3N5S07G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S07G0B0_bds supCol3N5Sl07_a0_eq supCol3N5Sl07_endN_eq supCol3N5Sl07_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G0B0.c ⟨⟨false, 2443885183264033259⟩, ⟨false, 2443885183264033259⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 15657832019188716⟩, ⟨false, 15657832019188716⟩⟩ ⟨⟨false, 134358666450826012⟩, ⟨false, 134358666450826012⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S07G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S07G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G0B0.c ⟨⟨false, 2443885183264033259⟩, ⟨false, 2443885183264033259⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 15657832019188716⟩, ⟨false, 15657832019188716⟩⟩ ⟨⟨false, 134358666450826012⟩, ⟨false, 134358666450826012⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S07G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G0B0.c ⟨⟨false, 2443885183264033259⟩, ⟨false, 2443885183264033259⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 15657832019188716⟩, ⟨false, 15657832019188716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S07G0B0.highPanels)) (congrArg₂ List.append supCol3N5S07G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G0B0.c ⟨⟨false, 2443885183264033259⟩, ⟨false, 2443885183264033259⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 15657832019188716⟩, ⟨false, 15657832019188716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S07G0B0.highPanels)) (congrArg₂ List.append supCol3N5S07G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G0B0.c ⟨⟨false, 2443885183264033259⟩, ⟨false, 2443885183264033259⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 15657832019188716⟩, ⟨false, 15657832019188716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S07G0B0.highPanels))) = []))))))
    supCol3N5S07G0B0_fin

private theorem supCol3N5S07G0_ok :
    checkSupportHGroupSpec [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466663805071609639⟩ supCol3N5S07G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S07G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S07G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S07G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S07G1_head :
    checkSupportHGroupHeader ⟨771, 640⟩ supCol3N5S07G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S07G1B0_bds :
    computeSubcellBounds ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩ ⟨false, 2466663805071609639⟩
      ⟨183009, 200000⟩ ⟨383009, 400000⟩ supCol3N5S07G1B0 =
      some (⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩, ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩, ⟨⟨false, 14177624410287255⟩, ⟨false, 14177624410287255⟩⟩, ⟨⟨false, 127850256420779789⟩, ⟨false, 127850256420779789⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B0.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 14177624410287255⟩, ⟨false, 14177624410287255⟩⟩ ⟨⟨false, 127850256420779789⟩, ⟨false, 127850256420779789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S07G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 27967460811689072⟩, ⟨false, 192760063811567928⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B0.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 14177624410287255⟩, ⟨false, 14177624410287255⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S07G1B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10400985522182419⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B0.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 14177624410287255⟩, ⟨false, 14177624410287255⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S07G1B0.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18497194678610461⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨183009, 200000⟩ ⟨383009, 400000⟩ supCol3N5S07G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 27967460811689072⟩, ⟨false, 192760063811567928⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10400985522182419⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18497194678610461⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S07G1B0_ok :
    checkSupportSubcellSpec [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466663805071609639⟩ ⟨183009, 200000⟩ ⟨383009, 400000⟩ supCol3N5S07G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S07G1B0_bds supCol3N5Sl07_a0_eq supCol3N5Sl07_endN_eq supCol3N5Sl07_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B0.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 14177624410287255⟩, ⟨false, 14177624410287255⟩⟩ ⟨⟨false, 127850256420779789⟩, ⟨false, 127850256420779789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S07G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S07G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B0.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 14177624410287255⟩, ⟨false, 14177624410287255⟩⟩ ⟨⟨false, 127850256420779789⟩, ⟨false, 127850256420779789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S07G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B0.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 14177624410287255⟩, ⟨false, 14177624410287255⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S07G1B0.highPanels)) (congrArg₂ List.append supCol3N5S07G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B0.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 14177624410287255⟩, ⟨false, 14177624410287255⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S07G1B0.highPanels)) (congrArg₂ List.append supCol3N5S07G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B0.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 14177624410287255⟩, ⟨false, 14177624410287255⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S07G1B0.highPanels))) = []))))))
    supCol3N5S07G1B0_fin

private theorem supCol3N5S07G1B1_bds :
    computeSubcellBounds ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩ ⟨false, 2466663805071609639⟩
      ⟨183009, 200000⟩ ⟨383009, 400000⟩ supCol3N5S07G1B1 =
      some (⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩, ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩, ⟨⟨false, 17320191698915077⟩, ⟨false, 17320191698915077⟩⟩, ⟨⟨false, 141311080505359493⟩, ⟨false, 141311080505359493⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B1.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17320191698915077⟩, ⟨false, 17320191698915077⟩⟩ ⟨⟨false, 141311080505359493⟩, ⟨false, 141311080505359493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S07G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17295398995949750⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B1_low1 :
    evalSupportLowChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B1.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17320191698915077⟩, ⟨false, 17320191698915077⟩⟩ ⟨⟨false, 141311080505359493⟩, ⟨false, 141311080505359493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S07G1B1.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11207630952084946⟩, ⟨false, 13179532345762739⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B1.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17320191698915077⟩, ⟨false, 17320191698915077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S07G1B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨23, 32⟩, [⟨false, 7444031043562705⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B1.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17320191698915077⟩, ⟨false, 17320191698915077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S07G1B1.highPanels =
      [some ⟨⟨23, 32⟩, ⟨1023, 1024⟩, [⟨false, 21269580672974154⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨183009, 200000⟩ ⟨383009, 400000⟩ supCol3N5S07G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17295398995949750⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11207630952084946⟩, ⟨false, 13179532345762739⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨23, 32⟩, [⟨false, 7444031043562705⟩]⟩,
      some ⟨⟨23, 32⟩, ⟨1023, 1024⟩, [⟨false, 21269580672974154⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S07G1B1_ok :
    checkSupportSubcellSpec [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466663805071609639⟩ ⟨183009, 200000⟩ ⟨383009, 400000⟩ supCol3N5S07G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S07G1B1_bds supCol3N5Sl07_a0_eq supCol3N5Sl07_endN_eq supCol3N5Sl07_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B1.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17320191698915077⟩, ⟨false, 17320191698915077⟩⟩ ⟨⟨false, 141311080505359493⟩, ⟨false, 141311080505359493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S07G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S07G1B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B1.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17320191698915077⟩, ⟨false, 17320191698915077⟩⟩ ⟨⟨false, 141311080505359493⟩, ⟨false, 141311080505359493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S07G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S07G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B1.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17320191698915077⟩, ⟨false, 17320191698915077⟩⟩ ⟨⟨false, 141311080505359493⟩, ⟨false, 141311080505359493⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S07G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B1.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17320191698915077⟩, ⟨false, 17320191698915077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S07G1B1.highPanels)) (congrArg₂ List.append supCol3N5S07G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B1.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17320191698915077⟩, ⟨false, 17320191698915077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S07G1B1.highPanels)) (congrArg₂ List.append supCol3N5S07G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B1.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17320191698915077⟩, ⟨false, 17320191698915077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S07G1B1.highPanels))) = []))))))
    supCol3N5S07G1B1_fin

private theorem supCol3N5S07G1B2_bds :
    computeSubcellBounds ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩ ⟨false, 2466663805071609639⟩
      ⟨183009, 200000⟩ ⟨383009, 400000⟩ supCol3N5S07G1B2 =
      some (⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩, ⟨⟨false, 2100323570540507247⟩, ⟨false, 2100323570540507247⟩⟩, ⟨⟨false, 18492112338519465⟩, ⟨false, 18492112338519465⟩⟩, ⟨⟨false, 146013540401856914⟩, ⟨false, 146013540401856914⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B2.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2100323570540507247⟩, ⟨false, 2100323570540507247⟩⟩ ⟨⟨false, 18492112338519465⟩, ⟨false, 18492112338519465⟩⟩ ⟨⟨false, 146013540401856914⟩, ⟨false, 146013540401856914⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S07G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4913925880334980⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B2.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2100323570540507247⟩, ⟨false, 2100323570540507247⟩⟩ ⟨⟨false, 18492112338519465⟩, ⟨false, 18492112338519465⟩⟩ ⟨⟨false, 146013540401856914⟩, ⟨false, 146013540401856914⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S07G1B2.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20310879259288683⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B2_low2 :
    evalSupportLowChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B2.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2100323570540507247⟩, ⟨false, 2100323570540507247⟩⟩ ⟨⟨false, 18492112338519465⟩, ⟨false, 18492112338519465⟩⟩ ⟨⟨false, 146013540401856914⟩, ⟨false, 146013540401856914⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S07G1B2.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3810267288176268⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B2.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2100323570540507247⟩, ⟨false, 2100323570540507247⟩⟩ ⟨⟨false, 18492112338519465⟩, ⟨false, 18492112338519465⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S07G1B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3826617949314984⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B2.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2100323570540507247⟩, ⟨false, 2100323570540507247⟩⟩ ⟨⟨false, 18492112338519465⟩, ⟨false, 18492112338519465⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S07G1B2.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨2873, 3584⟩, [⟨false, 9430664160313601⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B2_high2 :
    evalSupportHighChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B2.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2100323570540507247⟩, ⟨false, 2100323570540507247⟩⟩ ⟨⟨false, 18492112338519465⟩, ⟨false, 18492112338519465⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S07G1B2.highPanels =
      [some ⟨⟨2873, 3584⟩, ⟨1023, 1024⟩, [⟨false, 15078721977837818⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨183009, 200000⟩ ⟨383009, 400000⟩ supCol3N5S07G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4913925880334980⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20310879259288683⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3810267288176268⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3826617949314984⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨2873, 3584⟩, [⟨false, 9430664160313601⟩]⟩,
      some ⟨⟨2873, 3584⟩, ⟨1023, 1024⟩, [⟨false, 15078721977837818⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S07G1B2_ok :
    checkSupportSubcellSpec [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466663805071609639⟩ ⟨183009, 200000⟩ ⟨383009, 400000⟩ supCol3N5S07G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S07G1B2_bds supCol3N5Sl07_a0_eq supCol3N5Sl07_endN_eq supCol3N5Sl07_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B2.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2100323570540507247⟩, ⟨false, 2100323570540507247⟩⟩ ⟨⟨false, 18492112338519465⟩, ⟨false, 18492112338519465⟩⟩ ⟨⟨false, 146013540401856914⟩, ⟨false, 146013540401856914⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S07G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S07G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B2.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2100323570540507247⟩, ⟨false, 2100323570540507247⟩⟩ ⟨⟨false, 18492112338519465⟩, ⟨false, 18492112338519465⟩⟩ ⟨⟨false, 146013540401856914⟩, ⟨false, 146013540401856914⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S07G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S07G1B2_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B2.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2100323570540507247⟩, ⟨false, 2100323570540507247⟩⟩ ⟨⟨false, 18492112338519465⟩, ⟨false, 18492112338519465⟩⟩ ⟨⟨false, 146013540401856914⟩, ⟨false, 146013540401856914⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S07G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S07G1B2_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B2.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2100323570540507247⟩, ⟨false, 2100323570540507247⟩⟩ ⟨⟨false, 18492112338519465⟩, ⟨false, 18492112338519465⟩⟩ ⟨⟨false, 146013540401856914⟩, ⟨false, 146013540401856914⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S07G1B2.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B2.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2100323570540507247⟩, ⟨false, 2100323570540507247⟩⟩ ⟨⟨false, 18492112338519465⟩, ⟨false, 18492112338519465⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S07G1B2.highPanels)) (congrArg₂ List.append supCol3N5S07G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B2.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2100323570540507247⟩, ⟨false, 2100323570540507247⟩⟩ ⟨⟨false, 18492112338519465⟩, ⟨false, 18492112338519465⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S07G1B2.highPanels)) (congrArg₂ List.append supCol3N5S07G1B2_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B2.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2100323570540507247⟩, ⟨false, 2100323570540507247⟩⟩ ⟨⟨false, 18492112338519465⟩, ⟨false, 18492112338519465⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S07G1B2.highPanels)) (congrArg₂ List.append supCol3N5S07G1B2_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G1B2.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2100323570540507247⟩, ⟨false, 2100323570540507247⟩⟩ ⟨⟨false, 18492112338519465⟩, ⟨false, 18492112338519465⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S07G1B2.highPanels))) = []))))))))
    supCol3N5S07G1B2_fin

private theorem supCol3N5S07G1_ok :
    checkSupportHGroupSpec [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466663805071609639⟩ supCol3N5S07G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S07G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S07G1B0, supCol3N5S07G1B1, supCol3N5S07G1B2] at hsc
  cases hsc with
  | head => exact supCol3N5S07G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S07G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S07G1B2_ok
      | tail _ hsc =>
        nomatch hsc

private theorem supCol3N5S07G2_head :
    checkSupportHGroupHeader ⟨771, 640⟩ supCol3N5S07G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S07G2B0_bds :
    computeSubcellBounds ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩ ⟨false, 2466663805071609639⟩
      ⟨383009, 400000⟩ ⟨1, 1⟩ supCol3N5S07G2B0 =
      some (⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩, ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩, ⟨⟨false, 17115204112128703⟩, ⟨false, 17115204112128703⟩⟩, ⟨⟨false, 140472370509679657⟩, ⟨false, 140472370509679657⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G2B0.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17115204112128703⟩, ⟨false, 17115204112128703⟩⟩ ⟨⟨false, 140472370509679657⟩, ⟨false, 140472370509679657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S07G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17199725365193344⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G2B0_low1 :
    evalSupportLowChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G2B0.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17115204112128703⟩, ⟨false, 17115204112128703⟩⟩ ⟨⟨false, 140472370509679657⟩, ⟨false, 140472370509679657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S07G2B0.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11388309898678910⟩, ⟨false, 13180999758500999⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G2B0.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17115204112128703⟩, ⟨false, 17115204112128703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S07G2B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨23, 32⟩, [⟨false, 7420649336694482⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G2B0.c
      ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17115204112128703⟩, ⟨false, 17115204112128703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S07G2B0.highPanels =
      [some ⟨⟨23, 32⟩, ⟨1023, 1024⟩, [⟨false, 21269580672974154⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S07G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨383009, 400000⟩ ⟨1, 1⟩ supCol3N5S07G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17199725365193344⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11388309898678910⟩, ⟨false, 13180999758500999⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨23, 32⟩, [⟨false, 7420649336694482⟩]⟩,
      some ⟨⟨23, 32⟩, ⟨1023, 1024⟩, [⟨false, 21269580672974154⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S07G2B0_ok :
    checkSupportSubcellSpec [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466663805071609639⟩ ⟨383009, 400000⟩ ⟨1, 1⟩ supCol3N5S07G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S07G2B0_bds supCol3N5Sl07_a0_eq supCol3N5Sl07_endN_eq supCol3N5Sl07_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G2B0.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17115204112128703⟩, ⟨false, 17115204112128703⟩⟩ ⟨⟨false, 140472370509679657⟩, ⟨false, 140472370509679657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S07G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S07G2B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G2B0.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17115204112128703⟩, ⟨false, 17115204112128703⟩⟩ ⟨⟨false, 140472370509679657⟩, ⟨false, 140472370509679657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S07G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S07G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G2B0.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17115204112128703⟩, ⟨false, 17115204112128703⟩⟩ ⟨⟨false, 140472370509679657⟩, ⟨false, 140472370509679657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S07G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G2B0.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17115204112128703⟩, ⟨false, 17115204112128703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S07G2B0.highPanels)) (congrArg₂ List.append supCol3N5S07G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G2B0.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17115204112128703⟩, ⟨false, 17115204112128703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S07G2B0.highPanels)) (congrArg₂ List.append supCol3N5S07G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ supCol3N5S07G2B0.c ⟨⟨false, 2466663805071609639⟩, ⟨false, 2466663805071609639⟩⟩ ⟨⟨false, 2139506188911948051⟩, ⟨false, 2139506188911948051⟩⟩ ⟨⟨false, 17115204112128703⟩, ⟨false, 17115204112128703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S07G2B0.highPanels))) = []))))))
    supCol3N5S07G2B0_fin

private theorem supCol3N5S07G2_ok :
    checkSupportHGroupSpec [5] ⟨1541, 1280⟩ ⟨771, 640⟩ ⟨13, 5⟩ ⟨7303143, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466663805071609639⟩ supCol3N5S07G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S07G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S07G2B0] at hsc
  cases hsc with
  | head => exact supCol3N5S07G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip07_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip07 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip07_head supCol3N5Strip07_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S07G0, supCol3N5S07G1, supCol3N5S07G2] at hgrp
  cases hgrp with
  | head => exact supCol3N5S07G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S07G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S07G2_ok
      | tail _ hgrp =>
        nomatch hgrp

end BerryEsseen
