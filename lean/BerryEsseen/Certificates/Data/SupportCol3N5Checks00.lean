module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 00)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl00_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl00_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl00_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip00_dbase :
    computeStripDBaseHi supCol3N5Strip00.rhoLo supCol3N5Strip00.rhoHi supCol3N5Strip00.R
      supCol3N5Strip00.bRhoHiHi supCol3N5Strip00.bRhoLoHi supCol3N5Strip00.sRhoLo = some ⟨false, 2463217666201186048⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip00_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip00 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G0_head :
    checkSupportHGroupHeader ⟨3073, 2560⟩ supCol3N5S00G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G0B0_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨41653, 50000⟩ ⟨91653, 100000⟩ supCol3N5S00G0B0 =
      some (⟨⟨false, 2440643312108266880⟩, ⟨false, 2440643312108266880⟩⟩, ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩, ⟨⟨false, 15279377478125803⟩, ⟨false, 15279377478125803⟩⟩, ⟨⟨false, 132724989627186530⟩, ⟨false, 132724989627186530⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G0B0.c
      ⟨⟨false, 2440643312108266880⟩, ⟨false, 2440643312108266880⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 15279377478125803⟩, ⟨false, 15279377478125803⟩⟩ ⟨⟨false, 132724989627186530⟩, ⟨false, 132724989627186530⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29192423940987846⟩, ⟨false, 191455487039586964⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G0B0.c
      ⟨⟨false, 2440643312108266880⟩, ⟨false, 2440643312108266880⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 15279377478125803⟩, ⟨false, 15279377478125803⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨183, 256⟩, [⟨false, 7349497223859209⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G0B0.c
      ⟨⟨false, 2440643312108266880⟩, ⟨false, 2440643312108266880⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 15279377478125803⟩, ⟨false, 15279377478125803⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G0B0.highPanels =
      [some ⟨⟨183, 256⟩, ⟨1023, 1024⟩, [⟨false, 20833315160053854⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨41653, 50000⟩ ⟨91653, 100000⟩ supCol3N5S00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29192423940987846⟩, ⟨false, 191455487039586964⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨183, 256⟩, [⟨false, 7349497223859209⟩]⟩,
      some ⟨⟨183, 256⟩, ⟨1023, 1024⟩, [⟨false, 20833315160053854⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G0B0_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨41653, 50000⟩ ⟨91653, 100000⟩ supCol3N5S00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G0B0_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G0B0.c ⟨⟨false, 2440643312108266880⟩, ⟨false, 2440643312108266880⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 15279377478125803⟩, ⟨false, 15279377478125803⟩⟩ ⟨⟨false, 132724989627186530⟩, ⟨false, 132724989627186530⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S00G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G0B0.c ⟨⟨false, 2440643312108266880⟩, ⟨false, 2440643312108266880⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 15279377478125803⟩, ⟨false, 15279377478125803⟩⟩ ⟨⟨false, 132724989627186530⟩, ⟨false, 132724989627186530⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S00G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G0B0.c ⟨⟨false, 2440643312108266880⟩, ⟨false, 2440643312108266880⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 15279377478125803⟩, ⟨false, 15279377478125803⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G0B0.highPanels)) (congrArg₂ List.append supCol3N5S00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G0B0.c ⟨⟨false, 2440643312108266880⟩, ⟨false, 2440643312108266880⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 15279377478125803⟩, ⟨false, 15279377478125803⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G0B0.highPanels)) (congrArg₂ List.append supCol3N5S00G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G0B0.c ⟨⟨false, 2440643312108266880⟩, ⟨false, 2440643312108266880⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 15279377478125803⟩, ⟨false, 15279377478125803⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G0B0.highPanels))) = []))))))
    supCol3N5S00G0B0_fin

private theorem supCol3N5S00G0_ok :
    checkSupportHGroupSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ supCol3N5S00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S00G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S00G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S00G1_head :
    checkSupportHGroupHeader ⟨3073, 2560⟩ supCol3N5S00G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G1B0_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B0 =
      some (⟨⟨false, 2443878090133435171⟩, ⟨false, 2443878090133435171⟩⟩, ⟨⟨false, 2118012891294982914⟩, ⟨false, 2118012891294982914⟩⟩, ⟨⟨false, 11947517781023634⟩, ⟨false, 11947517781023634⟩⟩, ⟨⟨false, 117365029614510071⟩, ⟨false, 117365029614510071⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B0.c
      ⟨⟨false, 2443878090133435171⟩, ⟨false, 2443878090133435171⟩⟩ ⟨⟨false, 2118012891294982914⟩, ⟨false, 2118012891294982914⟩⟩ ⟨⟨false, 11947517781023634⟩, ⟨false, 11947517781023634⟩⟩ ⟨⟨false, 117365029614510071⟩, ⟨false, 117365029614510071⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28110471826321035⟩, ⟨false, 192020466466163018⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B0.c
      ⟨⟨false, 2443878090133435171⟩, ⟨false, 2443878090133435171⟩⟩ ⟨⟨false, 2118012891294982914⟩, ⟨false, 2118012891294982914⟩⟩ ⟨⟨false, 11947517781023634⟩, ⟨false, 11947517781023634⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17119917308071505⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B0.c
      ⟨⟨false, 2443878090133435171⟩, ⟨false, 2443878090133435171⟩⟩ ⟨⟨false, 2118012891294982914⟩, ⟨false, 2118012891294982914⟩⟩ ⟨⟨false, 11947517781023634⟩, ⟨false, 11947517781023634⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G1B0.highPanels =
      [some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11409147381294697⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28110471826321035⟩, ⟨false, 192020466466163018⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17119917308071505⟩]⟩,
      some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11409147381294697⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G1B0_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G1B0_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B0.c ⟨⟨false, 2443878090133435171⟩, ⟨false, 2443878090133435171⟩⟩ ⟨⟨false, 2118012891294982914⟩, ⟨false, 2118012891294982914⟩⟩ ⟨⟨false, 11947517781023634⟩, ⟨false, 11947517781023634⟩⟩ ⟨⟨false, 117365029614510071⟩, ⟨false, 117365029614510071⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B0.c ⟨⟨false, 2443878090133435171⟩, ⟨false, 2443878090133435171⟩⟩ ⟨⟨false, 2118012891294982914⟩, ⟨false, 2118012891294982914⟩⟩ ⟨⟨false, 11947517781023634⟩, ⟨false, 11947517781023634⟩⟩ ⟨⟨false, 117365029614510071⟩, ⟨false, 117365029614510071⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S00G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B0.c ⟨⟨false, 2443878090133435171⟩, ⟨false, 2443878090133435171⟩⟩ ⟨⟨false, 2118012891294982914⟩, ⟨false, 2118012891294982914⟩⟩ ⟨⟨false, 11947517781023634⟩, ⟨false, 11947517781023634⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G1B0.highPanels)) (congrArg₂ List.append supCol3N5S00G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B0.c ⟨⟨false, 2443878090133435171⟩, ⟨false, 2443878090133435171⟩⟩ ⟨⟨false, 2118012891294982914⟩, ⟨false, 2118012891294982914⟩⟩ ⟨⟨false, 11947517781023634⟩, ⟨false, 11947517781023634⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G1B0.highPanels)) (congrArg₂ List.append supCol3N5S00G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B0.c ⟨⟨false, 2443878090133435171⟩, ⟨false, 2443878090133435171⟩⟩ ⟨⟨false, 2118012891294982914⟩, ⟨false, 2118012891294982914⟩⟩ ⟨⟨false, 11947517781023634⟩, ⟨false, 11947517781023634⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G1B0.highPanels))) = []))))))
    supCol3N5S00G1B0_fin

private theorem supCol3N5S00G1B1_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B1 =
      some (⟨⟨false, 2460847253580226662⟩, ⟨false, 2460847253580226662⟩⟩, ⟨⟨false, 2072250380597489562⟩, ⟨false, 2072250380597489562⟩⟩, ⟨⟨false, 14655286259844041⟩, ⟨false, 14655286259844041⟩⟩, ⟨⟨false, 129986132664770986⟩, ⟨false, 129986132664770986⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B1.c
      ⟨⟨false, 2460847253580226662⟩, ⟨false, 2460847253580226662⟩⟩ ⟨⟨false, 2072250380597489562⟩, ⟨false, 2072250380597489562⟩⟩ ⟨⟨false, 14655286259844041⟩, ⟨false, 14655286259844041⟩⟩ ⟨⟨false, 129986132664770986⟩, ⟨false, 129986132664770986⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 23749149190023618⟩, ⟨false, 189555593680121501⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B1_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B1.c
      ⟨⟨false, 2460847253580226662⟩, ⟨false, 2460847253580226662⟩⟩ ⟨⟨false, 2072250380597489562⟩, ⟨false, 2072250380597489562⟩⟩ ⟨⟨false, 14655286259844041⟩, ⟨false, 14655286259844041⟩⟩ ⟨⟨false, 129986132664770986⟩, ⟨false, 129986132664770986⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G1B1.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4000708247043843⟩, ⟨false, 3111053952669726⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B1.c
      ⟨⟨false, 2460847253580226662⟩, ⟨false, 2460847253580226662⟩⟩ ⟨⟨false, 2072250380597489562⟩, ⟨false, 2072250380597489562⟩⟩ ⟨⟨false, 14655286259844041⟩, ⟨false, 14655286259844041⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G1B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10353433225812592⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B1.c
      ⟨⟨false, 2460847253580226662⟩, ⟨false, 2460847253580226662⟩⟩ ⟨⟨false, 2072250380597489562⟩, ⟨false, 2072250380597489562⟩⟩ ⟨⟨false, 14655286259844041⟩, ⟨false, 14655286259844041⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G1B1.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18209753029561897⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 23749149190023618⟩, ⟨false, 189555593680121501⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4000708247043843⟩, ⟨false, 3111053952669726⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10353433225812592⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18209753029561897⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G1B1_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G1B1_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B1.c ⟨⟨false, 2460847253580226662⟩, ⟨false, 2460847253580226662⟩⟩ ⟨⟨false, 2072250380597489562⟩, ⟨false, 2072250380597489562⟩⟩ ⟨⟨false, 14655286259844041⟩, ⟨false, 14655286259844041⟩⟩ ⟨⟨false, 129986132664770986⟩, ⟨false, 129986132664770986⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B1.c ⟨⟨false, 2460847253580226662⟩, ⟨false, 2460847253580226662⟩⟩ ⟨⟨false, 2072250380597489562⟩, ⟨false, 2072250380597489562⟩⟩ ⟨⟨false, 14655286259844041⟩, ⟨false, 14655286259844041⟩⟩ ⟨⟨false, 129986132664770986⟩, ⟨false, 129986132664770986⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B1.c ⟨⟨false, 2460847253580226662⟩, ⟨false, 2460847253580226662⟩⟩ ⟨⟨false, 2072250380597489562⟩, ⟨false, 2072250380597489562⟩⟩ ⟨⟨false, 14655286259844041⟩, ⟨false, 14655286259844041⟩⟩ ⟨⟨false, 129986132664770986⟩, ⟨false, 129986132664770986⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B1.c ⟨⟨false, 2460847253580226662⟩, ⟨false, 2460847253580226662⟩⟩ ⟨⟨false, 2072250380597489562⟩, ⟨false, 2072250380597489562⟩⟩ ⟨⟨false, 14655286259844041⟩, ⟨false, 14655286259844041⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G1B1.highPanels)) (congrArg₂ List.append supCol3N5S00G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B1.c ⟨⟨false, 2460847253580226662⟩, ⟨false, 2460847253580226662⟩⟩ ⟨⟨false, 2072250380597489562⟩, ⟨false, 2072250380597489562⟩⟩ ⟨⟨false, 14655286259844041⟩, ⟨false, 14655286259844041⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G1B1.highPanels)) (congrArg₂ List.append supCol3N5S00G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B1.c ⟨⟨false, 2460847253580226662⟩, ⟨false, 2460847253580226662⟩⟩ ⟨⟨false, 2072250380597489562⟩, ⟨false, 2072250380597489562⟩⟩ ⟨⟨false, 14655286259844041⟩, ⟨false, 14655286259844041⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G1B1.highPanels))) = []))))))
    supCol3N5S00G1B1_fin

private theorem supCol3N5S00G1B2_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B2 =
      some (⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩, ⟨⟨false, 1989052370494336076⟩, ⟨false, 1989052370494336076⟩⟩, ⟨⟨false, 16355457500012921⟩, ⟨false, 16355457500012921⟩⟩, ⟨⟨false, 137319185365513427⟩, ⟨false, 137319185365513427⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B2.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1989052370494336076⟩, ⟨false, 1989052370494336076⟩⟩ ⟨⟨false, 16355457500012921⟩, ⟨false, 16355457500012921⟩⟩ ⟨⟨false, 137319185365513427⟩, ⟨false, 137319185365513427⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16845839785181642⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B2.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1989052370494336076⟩, ⟨false, 1989052370494336076⟩⟩ ⟨⟨false, 16355457500012921⟩, ⟨false, 16355457500012921⟩⟩ ⟨⟨false, 137319185365513427⟩, ⟨false, 137319185365513427⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G1B2.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 10925384462923194⟩, ⟨false, 13179532345762739⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B2.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1989052370494336076⟩, ⟨false, 1989052370494336076⟩⟩ ⟨⟨false, 16355457500012921⟩, ⟨false, 16355457500012921⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G1B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5778782792479087⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B2.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1989052370494336076⟩, ⟨false, 1989052370494336076⟩⟩ ⟨⟨false, 16355457500012921⟩, ⟨false, 16355457500012921⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G1B2.highPanels =
      [some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22631269973376678⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16845839785181642⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 10925384462923194⟩, ⟨false, 13179532345762739⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5778782792479087⟩]⟩,
      some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22631269973376678⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G1B2_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G1B2_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B2.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1989052370494336076⟩, ⟨false, 1989052370494336076⟩⟩ ⟨⟨false, 16355457500012921⟩, ⟨false, 16355457500012921⟩⟩ ⟨⟨false, 137319185365513427⟩, ⟨false, 137319185365513427⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B2.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1989052370494336076⟩, ⟨false, 1989052370494336076⟩⟩ ⟨⟨false, 16355457500012921⟩, ⟨false, 16355457500012921⟩⟩ ⟨⟨false, 137319185365513427⟩, ⟨false, 137319185365513427⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B2.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1989052370494336076⟩, ⟨false, 1989052370494336076⟩⟩ ⟨⟨false, 16355457500012921⟩, ⟨false, 16355457500012921⟩⟩ ⟨⟨false, 137319185365513427⟩, ⟨false, 137319185365513427⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B2.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1989052370494336076⟩, ⟨false, 1989052370494336076⟩⟩ ⟨⟨false, 16355457500012921⟩, ⟨false, 16355457500012921⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G1B2.highPanels)) (congrArg₂ List.append supCol3N5S00G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B2.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1989052370494336076⟩, ⟨false, 1989052370494336076⟩⟩ ⟨⟨false, 16355457500012921⟩, ⟨false, 16355457500012921⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G1B2.highPanels)) (congrArg₂ List.append supCol3N5S00G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B2.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1989052370494336076⟩, ⟨false, 1989052370494336076⟩⟩ ⟨⟨false, 16355457500012921⟩, ⟨false, 16355457500012921⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G1B2.highPanels))) = []))))))
    supCol3N5S00G1B2_fin

private theorem supCol3N5S00G1B3_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B3 =
      some (⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩, ⟨⟨false, 1910904229002713361⟩, ⟨false, 1910904229002713361⟩⟩, ⟨⟨false, 17283138363741976⟩, ⟨false, 17283138363741976⟩⟩, ⟨⟨false, 141159845163749448⟩, ⟨false, 141159845163749448⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B3_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B3.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1910904229002713361⟩, ⟨false, 1910904229002713361⟩⟩ ⟨⟨false, 17283138363741976⟩, ⟨false, 17283138363741976⟩⟩ ⟨⟨false, 141159845163749448⟩, ⟨false, 141159845163749448⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14486145153808371⟩, ⟨false, 173746568465170902⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B3_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B3.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1910904229002713361⟩, ⟨false, 1910904229002713361⟩⟩ ⟨⟨false, 17283138363741976⟩, ⟨false, 17283138363741976⟩⟩ ⟨⟨false, 141159845163749448⟩, ⟨false, 141159845163749448⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G1B3.lowPanels =
      [some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 13922371708786412⟩, ⟨false, 18774509989465148⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B3_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B3.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1910904229002713361⟩, ⟨false, 1910904229002713361⟩⟩ ⟨⟨false, 17283138363741976⟩, ⟨false, 17283138363741976⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G1B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4045817694269188⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B3_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B3.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1910904229002713361⟩, ⟨false, 1910904229002713361⟩⟩ ⟨⟨false, 17283138363741976⟩, ⟨false, 17283138363741976⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G1B3.highPanels =
      [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 24008468196898841⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14486145153808371⟩, ⟨false, 173746568465170902⟩)]⟩,
      some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 13922371708786412⟩, ⟨false, 18774509989465148⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4045817694269188⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 24008468196898841⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G1B3_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G1B3_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B3.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1910904229002713361⟩, ⟨false, 1910904229002713361⟩⟩ ⟨⟨false, 17283138363741976⟩, ⟨false, 17283138363741976⟩⟩ ⟨⟨false, 141159845163749448⟩, ⟨false, 141159845163749448⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B3.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1910904229002713361⟩, ⟨false, 1910904229002713361⟩⟩ ⟨⟨false, 17283138363741976⟩, ⟨false, 17283138363741976⟩⟩ ⟨⟨false, 141159845163749448⟩, ⟨false, 141159845163749448⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B3.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1910904229002713361⟩, ⟨false, 1910904229002713361⟩⟩ ⟨⟨false, 17283138363741976⟩, ⟨false, 17283138363741976⟩⟩ ⟨⟨false, 141159845163749448⟩, ⟨false, 141159845163749448⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B3.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1910904229002713361⟩, ⟨false, 1910904229002713361⟩⟩ ⟨⟨false, 17283138363741976⟩, ⟨false, 17283138363741976⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G1B3.highPanels)) (congrArg₂ List.append supCol3N5S00G1B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B3.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1910904229002713361⟩, ⟨false, 1910904229002713361⟩⟩ ⟨⟨false, 17283138363741976⟩, ⟨false, 17283138363741976⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G1B3.highPanels)) (congrArg₂ List.append supCol3N5S00G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B3.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1910904229002713361⟩, ⟨false, 1910904229002713361⟩⟩ ⟨⟨false, 17283138363741976⟩, ⟨false, 17283138363741976⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G1B3.highPanels))) = []))))))
    supCol3N5S00G1B3_fin

private theorem supCol3N5S00G1B4_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B4 =
      some (⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩, ⟨⟨false, 1861612440909295216⟩, ⟨false, 1861612440909295216⟩⟩, ⟨⟨false, 17765083798814097⟩, ⟨false, 17765083798814097⟩⟩, ⟨⟨false, 143114454695517984⟩, ⟨false, 143114454695517984⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B4_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B4.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1861612440909295216⟩, ⟨false, 1861612440909295216⟩⟩ ⟨⟨false, 17765083798814097⟩, ⟨false, 17765083798814097⟩⟩ ⟨⟨false, 143114454695517984⟩, ⟨false, 143114454695517984⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6892900652708255⟩, ⟨false, 147259447956021705⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B4_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B4.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1861612440909295216⟩, ⟨false, 1861612440909295216⟩⟩ ⟨⟨false, 17765083798814097⟩, ⟨false, 17765083798814097⟩⟩ ⟨⟨false, 143114454695517984⟩, ⟨false, 143114454695517984⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G1B4.lowPanels =
      [some ⟨⟨4257, 25600⟩, ⟨36313, 102400⟩, [(⟨false, 21261540108872927⟩, ⟨false, 44953141926234012⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B4_low2 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B4.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1861612440909295216⟩, ⟨false, 1861612440909295216⟩⟩ ⟨⟨false, 17765083798814097⟩, ⟨false, 17765083798814097⟩⟩ ⟨⟨false, 143114454695517984⟩, ⟨false, 143114454695517984⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G1B4.lowPanels =
      [some ⟨⟨36313, 102400⟩, ⟨9, 25⟩, [(⟨false, 397496113834182⟩, ⟨false, 280911582160050⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B4_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B4.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1861612440909295216⟩, ⟨false, 1861612440909295216⟩⟩ ⟨⟨false, 17765083798814097⟩, ⟨false, 17765083798814097⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G1B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3682884638749305⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B4_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B4.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1861612440909295216⟩, ⟨false, 1861612440909295216⟩⟩ ⟨⟨false, 17765083798814097⟩, ⟨false, 17765083798814097⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G1B4.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨6595, 7168⟩, [⟨false, 20854845425174541⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B4_high2 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B4.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1861612440909295216⟩, ⟨false, 1861612440909295216⟩⟩ ⟨⟨false, 17765083798814097⟩, ⟨false, 17765083798814097⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G1B4.highPanels =
      [some ⟨⟨6595, 7168⟩, ⟨1023, 1024⟩, [⟨false, 3432857048176816⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6892900652708255⟩, ⟨false, 147259447956021705⟩)]⟩,
      some ⟨⟨4257, 25600⟩, ⟨36313, 102400⟩, [(⟨false, 21261540108872927⟩, ⟨false, 44953141926234012⟩)]⟩,
      some ⟨⟨36313, 102400⟩, ⟨9, 25⟩, [(⟨false, 397496113834182⟩, ⟨false, 280911582160050⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3682884638749305⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨6595, 7168⟩, [⟨false, 20854845425174541⟩]⟩,
      some ⟨⟨6595, 7168⟩, ⟨1023, 1024⟩, [⟨false, 3432857048176816⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G1B4_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G1B4_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1861612440909295216⟩, ⟨false, 1861612440909295216⟩⟩ ⟨⟨false, 17765083798814097⟩, ⟨false, 17765083798814097⟩⟩ ⟨⟨false, 143114454695517984⟩, ⟨false, 143114454695517984⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1861612440909295216⟩, ⟨false, 1861612440909295216⟩⟩ ⟨⟨false, 17765083798814097⟩, ⟨false, 17765083798814097⟩⟩ ⟨⟨false, 143114454695517984⟩, ⟨false, 143114454695517984⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1861612440909295216⟩, ⟨false, 1861612440909295216⟩⟩ ⟨⟨false, 17765083798814097⟩, ⟨false, 17765083798814097⟩⟩ ⟨⟨false, 143114454695517984⟩, ⟨false, 143114454695517984⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1861612440909295216⟩, ⟨false, 1861612440909295216⟩⟩ ⟨⟨false, 17765083798814097⟩, ⟨false, 17765083798814097⟩⟩ ⟨⟨false, 143114454695517984⟩, ⟨false, 143114454695517984⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G1B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1861612440909295216⟩, ⟨false, 1861612440909295216⟩⟩ ⟨⟨false, 17765083798814097⟩, ⟨false, 17765083798814097⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G1B4.highPanels)) (congrArg₂ List.append supCol3N5S00G1B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1861612440909295216⟩, ⟨false, 1861612440909295216⟩⟩ ⟨⟨false, 17765083798814097⟩, ⟨false, 17765083798814097⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G1B4.highPanels)) (congrArg₂ List.append supCol3N5S00G1B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1861612440909295216⟩, ⟨false, 1861612440909295216⟩⟩ ⟨⟨false, 17765083798814097⟩, ⟨false, 17765083798814097⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G1B4.highPanels)) (congrArg₂ List.append supCol3N5S00G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1861612440909295216⟩, ⟨false, 1861612440909295216⟩⟩ ⟨⟨false, 17765083798814097⟩, ⟨false, 17765083798814097⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G1B4.highPanels))) = []))))))))
    supCol3N5S00G1B4_fin

private theorem supCol3N5S00G1B5_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B5 =
      some (⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩, ⟨⟨false, 1834255834582123708⟩, ⟨false, 1834255834582123708⟩⟩, ⟨⟨false, 18010410307165022⟩, ⟨false, 18010410307165022⟩⟩, ⟨⟨false, 144099234383543351⟩, ⟨false, 144099234383543351⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B5_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B5.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1834255834582123708⟩, ⟨false, 1834255834582123708⟩⟩ ⟨⟨false, 18010410307165022⟩, ⟨false, 18010410307165022⟩⟩ ⟨⟨false, 144099234383543351⟩, ⟨false, 144099234383543351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G1B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4851850375757400⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B5_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B5.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1834255834582123708⟩, ⟨false, 1834255834582123708⟩⟩ ⟨⟨false, 18010410307165022⟩, ⟨false, 18010410307165022⟩⟩ ⟨⟨false, 144099234383543351⟩, ⟨false, 144099234383543351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G1B5.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20077689402269044⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B5_low2 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B5.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1834255834582123708⟩, ⟨false, 1834255834582123708⟩⟩ ⟨⟨false, 18010410307165022⟩, ⟨false, 18010410307165022⟩⟩ ⟨⟨false, 144099234383543351⟩, ⟨false, 144099234383543351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G1B5.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3731612688167104⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B5_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B5.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1834255834582123708⟩, ⟨false, 1834255834582123708⟩⟩ ⟨⟨false, 18010410307165022⟩, ⟨false, 18010410307165022⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G1B5.highPanels =
      [some ⟨⟨9, 25⟩, ⟨803, 1400⟩, [⟨false, 3490304981605241⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B5_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B5.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1834255834582123708⟩, ⟨false, 1834255834582123708⟩⟩ ⟨⟨false, 18010410307165022⟩, ⟨false, 18010410307165022⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G1B5.highPanels =
      [some ⟨⟨803, 1400⟩, ⟨2873, 3584⟩, [⟨false, 9433924891850468⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B5_high2 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B5.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1834255834582123708⟩, ⟨false, 1834255834582123708⟩⟩ ⟨⟨false, 18010410307165022⟩, ⟨false, 18010410307165022⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G1B5.highPanels =
      [some ⟨⟨2873, 3584⟩, ⟨1023, 1024⟩, [⟨false, 14960031422863511⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4851850375757400⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20077689402269044⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3731612688167104⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨803, 1400⟩, [⟨false, 3490304981605241⟩]⟩,
      some ⟨⟨803, 1400⟩, ⟨2873, 3584⟩, [⟨false, 9433924891850468⟩]⟩,
      some ⟨⟨2873, 3584⟩, ⟨1023, 1024⟩, [⟨false, 14960031422863511⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G1B5_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G1B5_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1834255834582123708⟩, ⟨false, 1834255834582123708⟩⟩ ⟨⟨false, 18010410307165022⟩, ⟨false, 18010410307165022⟩⟩ ⟨⟨false, 144099234383543351⟩, ⟨false, 144099234383543351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1834255834582123708⟩, ⟨false, 1834255834582123708⟩⟩ ⟨⟨false, 18010410307165022⟩, ⟨false, 18010410307165022⟩⟩ ⟨⟨false, 144099234383543351⟩, ⟨false, 144099234383543351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B5_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1834255834582123708⟩, ⟨false, 1834255834582123708⟩⟩ ⟨⟨false, 18010410307165022⟩, ⟨false, 18010410307165022⟩⟩ ⟨⟨false, 144099234383543351⟩, ⟨false, 144099234383543351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1834255834582123708⟩, ⟨false, 1834255834582123708⟩⟩ ⟨⟨false, 18010410307165022⟩, ⟨false, 18010410307165022⟩⟩ ⟨⟨false, 144099234383543351⟩, ⟨false, 144099234383543351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G1B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1834255834582123708⟩, ⟨false, 1834255834582123708⟩⟩ ⟨⟨false, 18010410307165022⟩, ⟨false, 18010410307165022⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G1B5.highPanels)) (congrArg₂ List.append supCol3N5S00G1B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1834255834582123708⟩, ⟨false, 1834255834582123708⟩⟩ ⟨⟨false, 18010410307165022⟩, ⟨false, 18010410307165022⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G1B5.highPanels)) (congrArg₂ List.append supCol3N5S00G1B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1834255834582123708⟩, ⟨false, 1834255834582123708⟩⟩ ⟨⟨false, 18010410307165022⟩, ⟨false, 18010410307165022⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G1B5.highPanels)) (congrArg₂ List.append supCol3N5S00G1B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1834255834582123708⟩, ⟨false, 1834255834582123708⟩⟩ ⟨⟨false, 18010410307165022⟩, ⟨false, 18010410307165022⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G1B5.highPanels))) = []))))))))
    supCol3N5S00G1B5_fin

private theorem supCol3N5S00G1B6_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B6 =
      some (⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩, ⟨⟨false, 1823861789863557349⟩, ⟨false, 1823861789863557349⟩⟩, ⟨⟨false, 18082788439213877⟩, ⟨false, 18082788439213877⟩⟩, ⟨⟨false, 144388488650673816⟩, ⟨false, 144388488650673816⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B6_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B6.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1823861789863557349⟩, ⟨false, 1823861789863557349⟩⟩ ⟨⟨false, 18082788439213877⟩, ⟨false, 18082788439213877⟩⟩ ⟨⟨false, 144388488650673816⟩, ⟨false, 144388488650673816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G1B6.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4536359610593220⟩, ⟨false, 132165816667896046⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B6_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B6.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1823861789863557349⟩, ⟨false, 1823861789863557349⟩⟩ ⟨⟨false, 18082788439213877⟩, ⟨false, 18082788439213877⟩⟩ ⟨⟨false, 144388488650673816⟩, ⟨false, 144388488650673816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G1B6.lowPanels =
      [some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 19528064238975410⟩, ⟨false, 56325042399357080⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B6_low2 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B6.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1823861789863557349⟩, ⟨false, 1823861789863557349⟩⟩ ⟨⟨false, 18082788439213877⟩, ⟨false, 18082788439213877⟩⟩ ⟨⟨false, 144388488650673816⟩, ⟨false, 144388488650673816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G1B6.lowPanels =
      [some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 3883929892436200⟩, ⟨false, 3447852258154799⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B6_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B6.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1823861789863557349⟩, ⟨false, 1823861789863557349⟩⟩ ⟨⟨false, 18082788439213877⟩, ⟨false, 18082788439213877⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G1B6.highPanels =
      [some ⟨⟨7, 20⟩, ⟨787, 1400⟩, [⟨false, 3934865201283726⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B6_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B6.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1823861789863557349⟩, ⟨false, 1823861789863557349⟩⟩ ⟨⟨false, 18082788439213877⟩, ⟨false, 18082788439213877⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G1B6.highPanels =
      [some ⟨⟨787, 1400⟩, ⟨185, 256⟩, [⟨false, 3664453866076880⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B6_high2 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B6.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1823861789863557349⟩, ⟨false, 1823861789863557349⟩⟩ ⟨⟨false, 18082788439213877⟩, ⟨false, 18082788439213877⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G1B6.highPanels =
      [some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 20789074930265052⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G1B6_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B6 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4536359610593220⟩, ⟨false, 132165816667896046⟩)]⟩,
      some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 19528064238975410⟩, ⟨false, 56325042399357080⟩)]⟩,
      some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 3883929892436200⟩, ⟨false, 3447852258154799⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨787, 1400⟩, [⟨false, 3934865201283726⟩]⟩,
      some ⟨⟨787, 1400⟩, ⟨185, 256⟩, [⟨false, 3664453866076880⟩]⟩,
      some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 20789074930265052⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G1B6_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨91653, 100000⟩ ⟨374959, 400000⟩ supCol3N5S00G1B6 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G1B6_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1823861789863557349⟩, ⟨false, 1823861789863557349⟩⟩ ⟨⟨false, 18082788439213877⟩, ⟨false, 18082788439213877⟩⟩ ⟨⟨false, 144388488650673816⟩, ⟨false, 144388488650673816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G1B6.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B6_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1823861789863557349⟩, ⟨false, 1823861789863557349⟩⟩ ⟨⟨false, 18082788439213877⟩, ⟨false, 18082788439213877⟩⟩ ⟨⟨false, 144388488650673816⟩, ⟨false, 144388488650673816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G1B6.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B6_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1823861789863557349⟩, ⟨false, 1823861789863557349⟩⟩ ⟨⟨false, 18082788439213877⟩, ⟨false, 18082788439213877⟩⟩ ⟨⟨false, 144388488650673816⟩, ⟨false, 144388488650673816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G1B6.lowPanels)) (congrArg₂ List.append supCol3N5S00G1B6_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1823861789863557349⟩, ⟨false, 1823861789863557349⟩⟩ ⟨⟨false, 18082788439213877⟩, ⟨false, 18082788439213877⟩⟩ ⟨⟨false, 144388488650673816⟩, ⟨false, 144388488650673816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G1B6.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1823861789863557349⟩, ⟨false, 1823861789863557349⟩⟩ ⟨⟨false, 18082788439213877⟩, ⟨false, 18082788439213877⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G1B6.highPanels)) (congrArg₂ List.append supCol3N5S00G1B6_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1823861789863557349⟩, ⟨false, 1823861789863557349⟩⟩ ⟨⟨false, 18082788439213877⟩, ⟨false, 18082788439213877⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G1B6.highPanels)) (congrArg₂ List.append supCol3N5S00G1B6_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1823861789863557349⟩, ⟨false, 1823861789863557349⟩⟩ ⟨⟨false, 18082788439213877⟩, ⟨false, 18082788439213877⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G1B6.highPanels)) (congrArg₂ List.append supCol3N5S00G1B6_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G1B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1823861789863557349⟩, ⟨false, 1823861789863557349⟩⟩ ⟨⟨false, 18082788439213877⟩, ⟨false, 18082788439213877⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G1B6.highPanels))) = []))))))))
    supCol3N5S00G1B6_fin

private theorem supCol3N5S00G1_ok :
    checkSupportHGroupSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ supCol3N5S00G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S00G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S00G1B0, supCol3N5S00G1B1, supCol3N5S00G1B2, supCol3N5S00G1B3, supCol3N5S00G1B4, supCol3N5S00G1B5, supCol3N5S00G1B6] at hsc
  cases hsc with
  | head => exact supCol3N5S00G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S00G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S00G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S00G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S00G1B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S00G1B5_ok
            | tail _ hsc =>
              cases hsc with
              | head => exact supCol3N5S00G1B6_ok
              | tail _ hsc =>
                nomatch hsc

private theorem supCol3N5S00G2_head :
    checkSupportHGroupHeader ⟨3073, 2560⟩ supCol3N5S00G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G2B0_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B0 =
      some (⟨⟨false, 2439536275462547613⟩, ⟨false, 2439536275462547613⟩⟩, ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩, ⟨⟨false, 12628017975547153⟩, ⟨false, 12628017975547153⟩⟩, ⟨⟨false, 120661151513526231⟩, ⟨false, 120661151513526231⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B0.c
      ⟨⟨false, 2439536275462547613⟩, ⟨false, 2439536275462547613⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 12628017975547153⟩, ⟨false, 12628017975547153⟩⟩ ⟨⟨false, 120661151513526231⟩, ⟨false, 120661151513526231⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 27831051601175252⟩, ⟨false, 191545897813061917⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B0.c
      ⟨⟨false, 2439536275462547613⟩, ⟨false, 2439536275462547613⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 12628017975547153⟩, ⟨false, 12628017975547153⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨1429, 1792⟩, [⟨false, 13652817366033440⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B0.c
      ⟨⟨false, 2439536275462547613⟩, ⟨false, 2439536275462547613⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 12628017975547153⟩, ⟨false, 12628017975547153⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B0.highPanels =
      [some ⟨⟨1429, 1792⟩, ⟨1023, 1024⟩, [⟨false, 15167567991279162⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 27831051601175252⟩, ⟨false, 191545897813061917⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨1429, 1792⟩, [⟨false, 13652817366033440⟩]⟩,
      some ⟨⟨1429, 1792⟩, ⟨1023, 1024⟩, [⟨false, 15167567991279162⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G2B0_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G2B0_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B0.c ⟨⟨false, 2439536275462547613⟩, ⟨false, 2439536275462547613⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 12628017975547153⟩, ⟨false, 12628017975547153⟩⟩ ⟨⟨false, 120661151513526231⟩, ⟨false, 120661151513526231⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B0.c ⟨⟨false, 2439536275462547613⟩, ⟨false, 2439536275462547613⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 12628017975547153⟩, ⟨false, 12628017975547153⟩⟩ ⟨⟨false, 120661151513526231⟩, ⟨false, 120661151513526231⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S00G2B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B0.c ⟨⟨false, 2439536275462547613⟩, ⟨false, 2439536275462547613⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 12628017975547153⟩, ⟨false, 12628017975547153⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B0.highPanels)) (congrArg₂ List.append supCol3N5S00G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B0.c ⟨⟨false, 2439536275462547613⟩, ⟨false, 2439536275462547613⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 12628017975547153⟩, ⟨false, 12628017975547153⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B0.highPanels)) (congrArg₂ List.append supCol3N5S00G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B0.c ⟨⟨false, 2439536275462547613⟩, ⟨false, 2439536275462547613⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 12628017975547153⟩, ⟨false, 12628017975547153⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G2B0.highPanels))) = []))))))
    supCol3N5S00G2B0_fin

private theorem supCol3N5S00G2B1_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B1 =
      some (⟨⟨false, 2456158965742778581⟩, ⟨false, 2456158965742778581⟩⟩, ⟨⟨false, 2099810614095721025⟩, ⟨false, 2099810614095721025⟩⟩, ⟨⟨false, 15197244010461046⟩, ⟨false, 15197244010461046⟩⟩, ⟨⟨false, 132367780937878318⟩, ⟨false, 132367780937878318⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B1_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B1.c
      ⟨⟨false, 2456158965742778581⟩, ⟨false, 2456158965742778581⟩⟩ ⟨⟨false, 2099810614095721025⟩, ⟨false, 2099810614095721025⟩⟩ ⟨⟨false, 15197244010461046⟩, ⟨false, 15197244010461046⟩⟩ ⟨⟨false, 132367780937878318⟩, ⟨false, 132367780937878318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7563, 25600⟩, [(⟨false, 21692339825402122⟩, ⟨false, 187052602981203707⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B1_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B1.c
      ⟨⟨false, 2456158965742778581⟩, ⟨false, 2456158965742778581⟩⟩ ⟨⟨false, 2099810614095721025⟩, ⟨false, 2099810614095721025⟩⟩ ⟨⟨false, 15197244010461046⟩, ⟨false, 15197244010461046⟩⟩ ⟨⟨false, 132367780937878318⟩, ⟨false, 132367780937878318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B1.lowPanels =
      [some ⟨⟨7563, 25600⟩, ⟨9, 25⟩, [(⟨false, 6243156173856618⟩, ⟨false, 5570453144115602⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B1_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B1.c
      ⟨⟨false, 2456158965742778581⟩, ⟨false, 2456158965742778581⟩⟩ ⟨⟨false, 2099810614095721025⟩, ⟨false, 2099810614095721025⟩⟩ ⟨⟨false, 15197244010461046⟩, ⟨false, 15197244010461046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 7952123522225947⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B1_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B1.c
      ⟨⟨false, 2456158965742778581⟩, ⟨false, 2456158965742778581⟩⟩ ⟨⟨false, 2099810614095721025⟩, ⟨false, 2099810614095721025⟩⟩ ⟨⟨false, 15197244010461046⟩, ⟨false, 15197244010461046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B1.highPanels =
      [some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 20395857924622256⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7563, 25600⟩, [(⟨false, 21692339825402122⟩, ⟨false, 187052602981203707⟩)]⟩,
      some ⟨⟨7563, 25600⟩, ⟨9, 25⟩, [(⟨false, 6243156173856618⟩, ⟨false, 5570453144115602⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 7952123522225947⟩]⟩,
      some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 20395857924622256⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G2B1_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G2B1_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B1.c ⟨⟨false, 2456158965742778581⟩, ⟨false, 2456158965742778581⟩⟩ ⟨⟨false, 2099810614095721025⟩, ⟨false, 2099810614095721025⟩⟩ ⟨⟨false, 15197244010461046⟩, ⟨false, 15197244010461046⟩⟩ ⟨⟨false, 132367780937878318⟩, ⟨false, 132367780937878318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B1.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B1.c ⟨⟨false, 2456158965742778581⟩, ⟨false, 2456158965742778581⟩⟩ ⟨⟨false, 2099810614095721025⟩, ⟨false, 2099810614095721025⟩⟩ ⟨⟨false, 15197244010461046⟩, ⟨false, 15197244010461046⟩⟩ ⟨⟨false, 132367780937878318⟩, ⟨false, 132367780937878318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B1.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B1.c ⟨⟨false, 2456158965742778581⟩, ⟨false, 2456158965742778581⟩⟩ ⟨⟨false, 2099810614095721025⟩, ⟨false, 2099810614095721025⟩⟩ ⟨⟨false, 15197244010461046⟩, ⟨false, 15197244010461046⟩⟩ ⟨⟨false, 132367780937878318⟩, ⟨false, 132367780937878318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G2B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B1.c ⟨⟨false, 2456158965742778581⟩, ⟨false, 2456158965742778581⟩⟩ ⟨⟨false, 2099810614095721025⟩, ⟨false, 2099810614095721025⟩⟩ ⟨⟨false, 15197244010461046⟩, ⟨false, 15197244010461046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B1.highPanels)) (congrArg₂ List.append supCol3N5S00G2B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B1.c ⟨⟨false, 2456158965742778581⟩, ⟨false, 2456158965742778581⟩⟩ ⟨⟨false, 2099810614095721025⟩, ⟨false, 2099810614095721025⟩⟩ ⟨⟨false, 15197244010461046⟩, ⟨false, 15197244010461046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B1.highPanels)) (congrArg₂ List.append supCol3N5S00G2B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B1.c ⟨⟨false, 2456158965742778581⟩, ⟨false, 2456158965742778581⟩⟩ ⟨⟨false, 2099810614095721025⟩, ⟨false, 2099810614095721025⟩⟩ ⟨⟨false, 15197244010461046⟩, ⟨false, 15197244010461046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G2B1.highPanels))) = []))))))
    supCol3N5S00G2B1_fin

private theorem supCol3N5S00G2B2_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B2 =
      some (⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩, ⟨⟨false, 2026150993027091964⟩, ⟨false, 2026150993027091964⟩⟩, ⟨⟨false, 16812312551917645⟩, ⟨false, 16812312551917645⟩⟩, ⟨⟨false, 139223836620305327⟩, ⟨false, 139223836620305327⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B2_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B2.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2026150993027091964⟩, ⟨false, 2026150993027091964⟩⟩ ⟨⟨false, 16812312551917645⟩, ⟨false, 16812312551917645⟩⟩ ⟨⟨false, 139223836620305327⟩, ⟨false, 139223836620305327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17062723160778778⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B2_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B2.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2026150993027091964⟩, ⟨false, 2026150993027091964⟩⟩ ⟨⟨false, 16812312551917645⟩, ⟨false, 16812312551917645⟩⟩ ⟨⟨false, 139223836620305327⟩, ⟨false, 139223836620305327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B2.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11060178974289240⟩, ⟨false, 13179532345762739⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B2_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B2.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2026150993027091964⟩, ⟨false, 2026150993027091964⟩⟩ ⟨⟨false, 16812312551917645⟩, ⟨false, 16812312551917645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨329, 512⟩, [⟨false, 4559477186325468⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B2_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B2.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2026150993027091964⟩, ⟨false, 2026150993027091964⟩⟩ ⟨⟨false, 16812312551917645⟩, ⟨false, 16812312551917645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B2.highPanels =
      [some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 23610830565027718⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17062723160778778⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11060178974289240⟩, ⟨false, 13179532345762739⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨329, 512⟩, [⟨false, 4559477186325468⟩]⟩,
      some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 23610830565027718⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G2B2_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G2B2_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B2.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2026150993027091964⟩, ⟨false, 2026150993027091964⟩⟩ ⟨⟨false, 16812312551917645⟩, ⟨false, 16812312551917645⟩⟩ ⟨⟨false, 139223836620305327⟩, ⟨false, 139223836620305327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B2.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B2.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2026150993027091964⟩, ⟨false, 2026150993027091964⟩⟩ ⟨⟨false, 16812312551917645⟩, ⟨false, 16812312551917645⟩⟩ ⟨⟨false, 139223836620305327⟩, ⟨false, 139223836620305327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B2.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B2.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2026150993027091964⟩, ⟨false, 2026150993027091964⟩⟩ ⟨⟨false, 16812312551917645⟩, ⟨false, 16812312551917645⟩⟩ ⟨⟨false, 139223836620305327⟩, ⟨false, 139223836620305327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G2B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B2.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2026150993027091964⟩, ⟨false, 2026150993027091964⟩⟩ ⟨⟨false, 16812312551917645⟩, ⟨false, 16812312551917645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B2.highPanels)) (congrArg₂ List.append supCol3N5S00G2B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B2.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2026150993027091964⟩, ⟨false, 2026150993027091964⟩⟩ ⟨⟨false, 16812312551917645⟩, ⟨false, 16812312551917645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B2.highPanels)) (congrArg₂ List.append supCol3N5S00G2B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B2.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2026150993027091964⟩, ⟨false, 2026150993027091964⟩⟩ ⟨⟨false, 16812312551917645⟩, ⟨false, 16812312551917645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G2B2.highPanels))) = []))))))
    supCol3N5S00G2B2_fin

private theorem supCol3N5S00G2B3_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B3 =
      some (⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩, ⟨⟨false, 1955301071910983862⟩, ⟨false, 1955301071910983862⟩⟩, ⟨⟨false, 17694226247892170⟩, ⟨false, 17694226247892170⟩⟩, ⟨⟨false, 142828757428515793⟩, ⟨false, 142828757428515793⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B3_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B3.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1955301071910983862⟩, ⟨false, 1955301071910983862⟩⟩ ⟨⟨false, 17694226247892170⟩, ⟨false, 17694226247892170⟩⟩ ⟨⟨false, 142828757428515793⟩, ⟨false, 142828757428515793⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6879615168917062⟩, ⟨false, 147259447956021705⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B3_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B3.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1955301071910983862⟩, ⟨false, 1955301071910983862⟩⟩ ⟨⟨false, 17694226247892170⟩, ⟨false, 17694226247892170⟩⟩ ⟨⟨false, 142828757428515793⟩, ⟨false, 142828757428515793⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B3.lowPanels =
      [some ⟨⟨4257, 25600⟩, ⟨36313, 102400⟩, [(⟨false, 21233005141190989⟩, ⟨false, 44953141926234012⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B3_low2 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B3.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1955301071910983862⟩, ⟨false, 1955301071910983862⟩⟩ ⟨⟨false, 17694226247892170⟩, ⟨false, 17694226247892170⟩⟩ ⟨⟨false, 142828757428515793⟩, ⟨false, 142828757428515793⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G2B3.lowPanels =
      [some ⟨⟨36313, 102400⟩, ⟨9, 25⟩, [(⟨false, 399347449635818⟩, ⟨false, 280911582160050⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B3_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B3.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1955301071910983862⟩, ⟨false, 1955301071910983862⟩⟩ ⟨⟨false, 17694226247892170⟩, ⟨false, 17694226247892170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3811397003575213⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B3_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B3.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1955301071910983862⟩, ⟨false, 1955301071910983862⟩⟩ ⟨⟨false, 17694226247892170⟩, ⟨false, 17694226247892170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B3.highPanels =
      [some ⟨⟨421, 700⟩, ⟨3439, 3584⟩, [⟨false, 23263839282606020⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B3_high2 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B3.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1955301071910983862⟩, ⟨false, 1955301071910983862⟩⟩ ⟨⟨false, 17694226247892170⟩, ⟨false, 17694226247892170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G2B3.highPanels =
      [some ⟨⟨3439, 3584⟩, ⟨1023, 1024⟩, [⟨false, 929552963053520⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6879615168917062⟩, ⟨false, 147259447956021705⟩)]⟩,
      some ⟨⟨4257, 25600⟩, ⟨36313, 102400⟩, [(⟨false, 21233005141190989⟩, ⟨false, 44953141926234012⟩)]⟩,
      some ⟨⟨36313, 102400⟩, ⟨9, 25⟩, [(⟨false, 399347449635818⟩, ⟨false, 280911582160050⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3811397003575213⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨3439, 3584⟩, [⟨false, 23263839282606020⟩]⟩,
      some ⟨⟨3439, 3584⟩, ⟨1023, 1024⟩, [⟨false, 929552963053520⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G2B3_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G2B3_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B3.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1955301071910983862⟩, ⟨false, 1955301071910983862⟩⟩ ⟨⟨false, 17694226247892170⟩, ⟨false, 17694226247892170⟩⟩ ⟨⟨false, 142828757428515793⟩, ⟨false, 142828757428515793⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B3.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1955301071910983862⟩, ⟨false, 1955301071910983862⟩⟩ ⟨⟨false, 17694226247892170⟩, ⟨false, 17694226247892170⟩⟩ ⟨⟨false, 142828757428515793⟩, ⟨false, 142828757428515793⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B3_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B3.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1955301071910983862⟩, ⟨false, 1955301071910983862⟩⟩ ⟨⟨false, 17694226247892170⟩, ⟨false, 17694226247892170⟩⟩ ⟨⟨false, 142828757428515793⟩, ⟨false, 142828757428515793⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B3_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B3.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1955301071910983862⟩, ⟨false, 1955301071910983862⟩⟩ ⟨⟨false, 17694226247892170⟩, ⟨false, 17694226247892170⟩⟩ ⟨⟨false, 142828757428515793⟩, ⟨false, 142828757428515793⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G2B3.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B3.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1955301071910983862⟩, ⟨false, 1955301071910983862⟩⟩ ⟨⟨false, 17694226247892170⟩, ⟨false, 17694226247892170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B3.highPanels)) (congrArg₂ List.append supCol3N5S00G2B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B3.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1955301071910983862⟩, ⟨false, 1955301071910983862⟩⟩ ⟨⟨false, 17694226247892170⟩, ⟨false, 17694226247892170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B3.highPanels)) (congrArg₂ List.append supCol3N5S00G2B3_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B3.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1955301071910983862⟩, ⟨false, 1955301071910983862⟩⟩ ⟨⟨false, 17694226247892170⟩, ⟨false, 17694226247892170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G2B3.highPanels)) (congrArg₂ List.append supCol3N5S00G2B3_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B3.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1955301071910983862⟩, ⟨false, 1955301071910983862⟩⟩ ⟨⟨false, 17694226247892170⟩, ⟨false, 17694226247892170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G2B3.highPanels))) = []))))))))
    supCol3N5S00G2B3_fin

private theorem supCol3N5S00G2B4_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B4 =
      some (⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩, ⟨⟨false, 1903374573201585399⟩, ⟨false, 1903374573201585399⟩⟩, ⟨⟨false, 17921995361091640⟩, ⟨false, 17921995361091640⟩⟩, ⟨⟨false, 143745100289598412⟩, ⟨false, 143745100289598412⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B4_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B4.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1903374573201585399⟩, ⟨false, 1903374573201585399⟩⟩ ⟨⟨false, 17921995361091640⟩, ⟨false, 17921995361091640⟩⟩ ⟨⟨false, 143745100289598412⟩, ⟨false, 143745100289598412⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4840241052019776⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B4_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B4.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1903374573201585399⟩, ⟨false, 1903374573201585399⟩⟩ ⟨⟨false, 17921995361091640⟩, ⟨false, 17921995361091640⟩⟩ ⟨⟨false, 143745100289598412⟩, ⟨false, 143745100289598412⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B4.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20033500477546757⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B4_low2 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B4.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1903374573201585399⟩, ⟨false, 1903374573201585399⟩⟩ ⟨⟨false, 17921995361091640⟩, ⟨false, 17921995361091640⟩⟩ ⟨⟨false, 143745100289598412⟩, ⟨false, 143745100289598412⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G2B4.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3731787620291697⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B4_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B4.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1903374573201585399⟩, ⟨false, 1903374573201585399⟩⟩ ⟨⟨false, 17921995361091640⟩, ⟨false, 17921995361091640⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3717385756386957⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B4_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B4.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1903374573201585399⟩, ⟨false, 1903374573201585399⟩⟩ ⟨⟨false, 17921995361091640⟩, ⟨false, 17921995361091640⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B4.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨6029, 7168⟩, [⟨false, 13164981582862232⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B4_high2 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B4.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1903374573201585399⟩, ⟨false, 1903374573201585399⟩⟩ ⟨⟨false, 17921995361091640⟩, ⟨false, 17921995361091640⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G2B4.highPanels =
      [some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11045097163746502⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4840241052019776⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20033500477546757⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3731787620291697⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3717385756386957⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨6029, 7168⟩, [⟨false, 13164981582862232⟩]⟩,
      some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11045097163746502⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G2B4_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G2B4_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1903374573201585399⟩, ⟨false, 1903374573201585399⟩⟩ ⟨⟨false, 17921995361091640⟩, ⟨false, 17921995361091640⟩⟩ ⟨⟨false, 143745100289598412⟩, ⟨false, 143745100289598412⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1903374573201585399⟩, ⟨false, 1903374573201585399⟩⟩ ⟨⟨false, 17921995361091640⟩, ⟨false, 17921995361091640⟩⟩ ⟨⟨false, 143745100289598412⟩, ⟨false, 143745100289598412⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1903374573201585399⟩, ⟨false, 1903374573201585399⟩⟩ ⟨⟨false, 17921995361091640⟩, ⟨false, 17921995361091640⟩⟩ ⟨⟨false, 143745100289598412⟩, ⟨false, 143745100289598412⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1903374573201585399⟩, ⟨false, 1903374573201585399⟩⟩ ⟨⟨false, 17921995361091640⟩, ⟨false, 17921995361091640⟩⟩ ⟨⟨false, 143745100289598412⟩, ⟨false, 143745100289598412⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G2B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1903374573201585399⟩, ⟨false, 1903374573201585399⟩⟩ ⟨⟨false, 17921995361091640⟩, ⟨false, 17921995361091640⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B4.highPanels)) (congrArg₂ List.append supCol3N5S00G2B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1903374573201585399⟩, ⟨false, 1903374573201585399⟩⟩ ⟨⟨false, 17921995361091640⟩, ⟨false, 17921995361091640⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B4.highPanels)) (congrArg₂ List.append supCol3N5S00G2B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1903374573201585399⟩, ⟨false, 1903374573201585399⟩⟩ ⟨⟨false, 17921995361091640⟩, ⟨false, 17921995361091640⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G2B4.highPanels)) (congrArg₂ List.append supCol3N5S00G2B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B4.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1903374573201585399⟩, ⟨false, 1903374573201585399⟩⟩ ⟨⟨false, 17921995361091640⟩, ⟨false, 17921995361091640⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G2B4.highPanels))) = []))))))))
    supCol3N5S00G2B4_fin

private theorem supCol3N5S00G2B5_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B5 =
      some (⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩, ⟨⟨false, 1890971085965737995⟩, ⟨false, 1890971085965737995⟩⟩, ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩, ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B5_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B5.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1890971085965737995⟩, ⟨false, 1890971085965737995⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4851212395474363⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B5_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B5.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1890971085965737995⟩, ⟨false, 1890971085965737995⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B5.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20075260794883663⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B5_low2 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B5.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1890971085965737995⟩, ⟨false, 1890971085965737995⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G2B5.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3738011220760398⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B5_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B5.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1890971085965737995⟩, ⟨false, 1890971085965737995⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B5.highPanels =
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3619088225480819⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B5_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B5.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1890971085965737995⟩, ⟨false, 1890971085965737995⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B5.highPanels =
      [some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 5992092607897664⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B5_high2 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B5.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1890971085965737995⟩, ⟨false, 1890971085965737995⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G2B5.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18256415594887121⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4851212395474363⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20075260794883663⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3738011220760398⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3619088225480819⟩]⟩,
      some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 5992092607897664⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18256415594887121⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G2B5_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G2B5_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1890971085965737995⟩, ⟨false, 1890971085965737995⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B5.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1890971085965737995⟩, ⟨false, 1890971085965737995⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B5.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B5_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1890971085965737995⟩, ⟨false, 1890971085965737995⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G2B5.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1890971085965737995⟩, ⟨false, 1890971085965737995⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G2B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1890971085965737995⟩, ⟨false, 1890971085965737995⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B5.highPanels)) (congrArg₂ List.append supCol3N5S00G2B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1890971085965737995⟩, ⟨false, 1890971085965737995⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B5.highPanels)) (congrArg₂ List.append supCol3N5S00G2B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1890971085965737995⟩, ⟨false, 1890971085965737995⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G2B5.highPanels)) (congrArg₂ List.append supCol3N5S00G2B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B5.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1890971085965737995⟩, ⟨false, 1890971085965737995⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G2B5.highPanels))) = []))))))))
    supCol3N5S00G2B5_fin

private theorem supCol3N5S00G2B6_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B6 =
      some (⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩, ⟨⟨false, 1886434513853501763⟩, ⟨false, 1886434513853501763⟩⟩, ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩, ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B6_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B6.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1886434513853501763⟩, ⟨false, 1886434513853501763⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B6.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4851212394817647⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B6_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B6.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1886434513853501763⟩, ⟨false, 1886434513853501763⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B6.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20075260794883663⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B6_low2 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B6.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1886434513853501763⟩, ⟨false, 1886434513853501763⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G2B6.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3737414187709976⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B6_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B6.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1886434513853501763⟩, ⟨false, 1886434513853501763⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B6.highPanels =
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3618266820437499⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B6_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B6.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1886434513853501763⟩, ⟨false, 1886434513853501763⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B6.highPanels =
      [some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 5992092607897664⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B6_high2 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B6.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1886434513853501763⟩, ⟨false, 1886434513853501763⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G2B6.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18271860740792550⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B6_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B6 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4851212394817647⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20075260794883663⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3737414187709976⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3618266820437499⟩]⟩,
      some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 5992092607897664⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18271860740792550⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G2B6_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B6 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G2B6_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1886434513853501763⟩, ⟨false, 1886434513853501763⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B6.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B6_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1886434513853501763⟩, ⟨false, 1886434513853501763⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B6.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B6_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1886434513853501763⟩, ⟨false, 1886434513853501763⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G2B6.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B6_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1886434513853501763⟩, ⟨false, 1886434513853501763⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G2B6.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1886434513853501763⟩, ⟨false, 1886434513853501763⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B6.highPanels)) (congrArg₂ List.append supCol3N5S00G2B6_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1886434513853501763⟩, ⟨false, 1886434513853501763⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B6.highPanels)) (congrArg₂ List.append supCol3N5S00G2B6_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1886434513853501763⟩, ⟨false, 1886434513853501763⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G2B6.highPanels)) (congrArg₂ List.append supCol3N5S00G2B6_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B6.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1886434513853501763⟩, ⟨false, 1886434513853501763⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G2B6.highPanels))) = []))))))))
    supCol3N5S00G2B6_fin

private theorem supCol3N5S00G2B7_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B7 =
      some (⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩, ⟨⟨false, 1885468499648394493⟩, ⟨false, 1885468499648394493⟩⟩, ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩, ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B7_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B7.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1885468499648394493⟩, ⟨false, 1885468499648394493⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B7.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4851212394677551⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B7_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B7.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1885468499648394493⟩, ⟨false, 1885468499648394493⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B7.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20075260794883663⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B7_low2 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B7.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1885468499648394493⟩, ⟨false, 1885468499648394493⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G2B7.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3737287646284477⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B7_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B7.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1885468499648394493⟩, ⟨false, 1885468499648394493⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B7.highPanels =
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3618092074054278⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B7_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B7.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1885468499648394493⟩, ⟨false, 1885468499648394493⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B7.highPanels =
      [some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 5992092607897664⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B7_high2 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B7.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1885468499648394493⟩, ⟨false, 1885468499648394493⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G2B7.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18271860740792550⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B7_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B7 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4851212394677551⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20075260794883663⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3737287646284477⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3618092074054278⟩]⟩,
      some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 5992092607897664⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18271860740792550⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G2B7_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B7 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G2B7_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B7.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1885468499648394493⟩, ⟨false, 1885468499648394493⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B7.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B7_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B7.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1885468499648394493⟩, ⟨false, 1885468499648394493⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B7.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B7_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B7.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1885468499648394493⟩, ⟨false, 1885468499648394493⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G2B7.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B7_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B7.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1885468499648394493⟩, ⟨false, 1885468499648394493⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G2B7.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B7.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1885468499648394493⟩, ⟨false, 1885468499648394493⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B7.highPanels)) (congrArg₂ List.append supCol3N5S00G2B7_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B7.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1885468499648394493⟩, ⟨false, 1885468499648394493⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B7.highPanels)) (congrArg₂ List.append supCol3N5S00G2B7_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B7.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1885468499648394493⟩, ⟨false, 1885468499648394493⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G2B7.highPanels)) (congrArg₂ List.append supCol3N5S00G2B7_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B7.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1885468499648394493⟩, ⟨false, 1885468499648394493⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G2B7.highPanels))) = []))))))))
    supCol3N5S00G2B7_fin

private theorem supCol3N5S00G2B8_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B8 =
      some (⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩, ⟨⟨false, 1876042743300401266⟩, ⟨false, 1876042743300401266⟩⟩, ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩, ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B8_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B8.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1876042743300401266⟩, ⟨false, 1876042743300401266⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B8.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4851212393305927⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B8_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B8.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1876042743300401266⟩, ⟨false, 1876042743300401266⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B8.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20075260794883663⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B8_low2 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B8.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1876042743300401266⟩, ⟨false, 1876042743300401266⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G2B8.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3736078277429890⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B8_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B8.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1876042743300401266⟩, ⟨false, 1876042743300401266⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G2B8.highPanels =
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3616390008601553⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B8_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B8.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1876042743300401266⟩, ⟨false, 1876042743300401266⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G2B8.highPanels =
      [some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 5992092607897664⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B8_high2 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B8.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1876042743300401266⟩, ⟨false, 1876042743300401266⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S00G2B8.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18271860740792550⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G2B8_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B8 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4851212393305927⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20075260794883663⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3736078277429890⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3616390008601553⟩]⟩,
      some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 5992092607897664⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18271860740792550⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G2B8_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨374959, 400000⟩ ⟨151653, 160000⟩ supCol3N5S00G2B8 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G2B8_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B8.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1876042743300401266⟩, ⟨false, 1876042743300401266⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B8.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B8_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B8.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1876042743300401266⟩, ⟨false, 1876042743300401266⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B8.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B8_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B8.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1876042743300401266⟩, ⟨false, 1876042743300401266⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G2B8.lowPanels)) (congrArg₂ List.append supCol3N5S00G2B8_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B8.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1876042743300401266⟩, ⟨false, 1876042743300401266⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 144079773608458286⟩, ⟨false, 144079773608458286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G2B8.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B8.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1876042743300401266⟩, ⟨false, 1876042743300401266⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G2B8.highPanels)) (congrArg₂ List.append supCol3N5S00G2B8_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B8.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1876042743300401266⟩, ⟨false, 1876042743300401266⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G2B8.highPanels)) (congrArg₂ List.append supCol3N5S00G2B8_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B8.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1876042743300401266⟩, ⟨false, 1876042743300401266⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S00G2B8.highPanels)) (congrArg₂ List.append supCol3N5S00G2B8_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G2B8.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 1876042743300401266⟩, ⟨false, 1876042743300401266⟩⟩ ⟨⟨false, 18005545980464236⟩, ⟨false, 18005545980464236⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S00G2B8.highPanels))) = []))))))))
    supCol3N5S00G2B8_fin

private theorem supCol3N5S00G2_ok :
    checkSupportHGroupSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ supCol3N5S00G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S00G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S00G2B0, supCol3N5S00G2B1, supCol3N5S00G2B2, supCol3N5S00G2B3, supCol3N5S00G2B4, supCol3N5S00G2B5, supCol3N5S00G2B6, supCol3N5S00G2B7, supCol3N5S00G2B8] at hsc
  cases hsc with
  | head => exact supCol3N5S00G2B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S00G2B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S00G2B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S00G2B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S00G2B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S00G2B5_ok
            | tail _ hsc =>
              cases hsc with
              | head => exact supCol3N5S00G2B6_ok
              | tail _ hsc =>
                cases hsc with
                | head => exact supCol3N5S00G2B7_ok
                | tail _ hsc =>
                  cases hsc with
                  | head => exact supCol3N5S00G2B8_ok
                  | tail _ hsc =>
                    nomatch hsc

private theorem supCol3N5S00G3_head :
    checkSupportHGroupHeader ⟨3073, 2560⟩ supCol3N5S00G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G3B0_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨151653, 160000⟩ ⟨191653, 200000⟩ supCol3N5S00G3B0 =
      some (⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩, ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩, ⟨⟨false, 17375602305395969⟩, ⟨false, 17375602305395969⟩⟩, ⟨⟨false, 141536940596394550⟩, ⟨false, 141536940596394550⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G3B0_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G3B0.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 17375602305395969⟩, ⟨false, 17375602305395969⟩⟩ ⟨⟨false, 141536940596394550⟩, ⟨false, 141536940596394550⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11778532747858357⟩, ⟨false, 166667324362224020⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G3B0_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G3B0.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 17375602305395969⟩, ⟨false, 17375602305395969⟩⟩ ⟨⟨false, 141536940596394550⟩, ⟨false, 141536940596394550⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G3B0.lowPanels =
      [some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 16683239645074499⟩, ⟨false, 25845572257478986⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G3B0_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G3B0.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 17375602305395969⟩, ⟨false, 17375602305395969⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G3B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4056296971166903⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G3B0_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G3B0.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 17375602305395969⟩, ⟨false, 17375602305395969⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G3B0.highPanels =
      [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 23970974602272398⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G3B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨151653, 160000⟩ ⟨191653, 200000⟩ supCol3N5S00G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11778532747858357⟩, ⟨false, 166667324362224020⟩)]⟩,
      some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 16683239645074499⟩, ⟨false, 25845572257478986⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4056296971166903⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 23970974602272398⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G3B0_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨151653, 160000⟩ ⟨191653, 200000⟩ supCol3N5S00G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G3B0_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G3B0.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 17375602305395969⟩, ⟨false, 17375602305395969⟩⟩ ⟨⟨false, 141536940596394550⟩, ⟨false, 141536940596394550⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S00G3B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G3B0.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 17375602305395969⟩, ⟨false, 17375602305395969⟩⟩ ⟨⟨false, 141536940596394550⟩, ⟨false, 141536940596394550⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S00G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G3B0.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 17375602305395969⟩, ⟨false, 17375602305395969⟩⟩ ⟨⟨false, 141536940596394550⟩, ⟨false, 141536940596394550⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G3B0.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 17375602305395969⟩, ⟨false, 17375602305395969⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G3B0.highPanels)) (congrArg₂ List.append supCol3N5S00G3B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G3B0.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 17375602305395969⟩, ⟨false, 17375602305395969⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G3B0.highPanels)) (congrArg₂ List.append supCol3N5S00G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G3B0.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 17375602305395969⟩, ⟨false, 17375602305395969⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G3B0.highPanels))) = []))))))
    supCol3N5S00G3B0_fin

private theorem supCol3N5S00G3_ok :
    checkSupportHGroupSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ supCol3N5S00G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S00G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S00G3B0] at hsc
  cases hsc with
  | head => exact supCol3N5S00G3B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S00G4_head :
    checkSupportHGroupHeader ⟨3073, 2560⟩ supCol3N5S00G4 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G4B0_bds :
    computeSubcellBounds ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩ ⟨false, 2463217666201186048⟩
      ⟨191653, 200000⟩ ⟨1, 1⟩ supCol3N5S00G4B0 =
      some (⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩, ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩, ⟨⟨false, 16738685816211916⟩, ⟨false, 16738685816211916⟩⟩, ⟨⟨false, 138918648267136298⟩, ⟨false, 138918648267136298⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G4B0_low0 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G4B0.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 16738685816211916⟩, ⟨false, 16738685816211916⟩⟩ ⟨⟨false, 138918648267136298⟩, ⟨false, 138918648267136298⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G4B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17027957131335663⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G4B0_low1 :
    evalSupportLowChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G4B0.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 16738685816211916⟩, ⟨false, 16738685816211916⟩⟩ ⟨⟨false, 138918648267136298⟩, ⟨false, 138918648267136298⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G4B0.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11040822831504631⟩, ⟨false, 13179532345762739⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G4B0_high0 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G4B0.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 16738685816211916⟩, ⟨false, 16738685816211916⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S00G4B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨329, 512⟩, [⟨false, 4551283722029445⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G4B0_high1 :
    evalSupportHighChunk16 [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G4B0.c
      ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 16738685816211916⟩, ⟨false, 16738685816211916⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S00G4B0.highPanels =
      [some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 23610830565027718⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S00G4B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨191653, 200000⟩ ⟨1, 1⟩ supCol3N5S00G4B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17027957131335663⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11040822831504631⟩, ⟨false, 13179532345762739⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨329, 512⟩, [⟨false, 4551283722029445⟩]⟩,
      some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 23610830565027718⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S00G4B0_ok :
    checkSupportSubcellSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ ⟨191653, 200000⟩ ⟨1, 1⟩ supCol3N5S00G4B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S00G4B0_bds supCol3N5Sl00_a0_eq supCol3N5Sl00_endN_eq supCol3N5Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G4B0.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 16738685816211916⟩, ⟨false, 16738685816211916⟩⟩ ⟨⟨false, 138918648267136298⟩, ⟨false, 138918648267136298⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G4B0.lowPanels)) (congrArg₂ List.append supCol3N5S00G4B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G4B0.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 16738685816211916⟩, ⟨false, 16738685816211916⟩⟩ ⟨⟨false, 138918648267136298⟩, ⟨false, 138918648267136298⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G4B0.lowPanels)) (congrArg₂ List.append supCol3N5S00G4B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G4B0.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 16738685816211916⟩, ⟨false, 16738685816211916⟩⟩ ⟨⟨false, 138918648267136298⟩, ⟨false, 138918648267136298⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G4B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G4B0.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 16738685816211916⟩, ⟨false, 16738685816211916⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S00G4B0.highPanels)) (congrArg₂ List.append supCol3N5S00G4B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G4B0.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 16738685816211916⟩, ⟨false, 16738685816211916⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S00G4B0.highPanels)) (congrArg₂ List.append supCol3N5S00G4B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ supCol3N5S00G4B0.c ⟨⟨false, 2463217666201186048⟩, ⟨false, 2463217666201186048⟩⟩ ⟨⟨false, 2118795441722337149⟩, ⟨false, 2118795441722337149⟩⟩ ⟨⟨false, 16738685816211916⟩, ⟨false, 16738685816211916⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S00G4B0.highPanels))) = []))))))
    supCol3N5S00G4B0_fin

private theorem supCol3N5S00G4_ok :
    checkSupportHGroupSpec [5] ⟨6, 5⟩ ⟨3073, 2560⟩ ⟨13, 5⟩ ⟨93611013, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2463217666201186048⟩ supCol3N5S00G4 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S00G4_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S00G4B0] at hsc
  cases hsc with
  | head => exact supCol3N5S00G4B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip00_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip00 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip00_head supCol3N5Strip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S00G0, supCol3N5S00G1, supCol3N5S00G2, supCol3N5S00G3, supCol3N5S00G4] at hgrp
  cases hgrp with
  | head => exact supCol3N5S00G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S00G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S00G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N5S00G3_ok
        | tail _ hgrp =>
          cases hgrp with
          | head => exact supCol3N5S00G4_ok
          | tail _ hgrp =>
            nomatch hgrp

end BerryEsseen
