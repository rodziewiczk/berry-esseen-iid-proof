module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Data

/-!
# Bounded-Support Prawitz Cover `6 ≤ n ≤ 7` on `[237/200, 7361/4000]` — Kernel Verification (Slice 02)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N6To7Sl02_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl02_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl02_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip02_dbase :
    computeStripDBaseHi supCol3N6To7Strip02.rhoLo supCol3N6To7Strip02.rhoHi supCol3N6To7Strip02.R
      supCol3N6To7Strip02.bRhoHiHi supCol3N6To7Strip02.bRhoLoHi supCol3N6To7Strip02.sRhoLo = some ⟨false, 2453896521809054593⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip02_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip02 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S02G0_head :
    checkSupportHGroupHeader ⟨951, 800⟩ supCol3N6To7S02G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S02G0B0_bds :
    computeSubcellBounds ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ ⟨939665951, 1000000000⟩ ⟨false, 2453896521809054593⟩
      ⟨84121, 100000⟩ ⟨1, 1⟩ supCol3N6To7S02G0B0 =
      some (⟨⟨false, 2453896521809054593⟩, ⟨false, 2453896521809054593⟩⟩, ⟨⟨false, 2062688144790482164⟩, ⟨false, 2062688144790482164⟩⟩, ⟨⟨false, 16978513366445605⟩, ⟨false, 16978513366445605⟩⟩, ⟨⟨false, 139910304039516438⟩, ⟨false, 139910304039516438⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S02G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ supCol3N6To7S02G0B0.c
      ⟨⟨false, 2453896521809054593⟩, ⟨false, 2453896521809054593⟩⟩ ⟨⟨false, 2062688144790482164⟩, ⟨false, 2062688144790482164⟩⟩ ⟨⟨false, 16978513366445605⟩, ⟨false, 16978513366445605⟩⟩ ⟨⟨false, 139910304039516438⟩, ⟨false, 139910304039516438⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S02G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨599, 5120⟩, [(⟨false, 3149099048295732⟩, ⟨false, 112906262808395903⟩), (⟨false, 3549583077816643⟩, ⟨false, 110947358482280319⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S02G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ supCol3N6To7S02G0B0.c
      ⟨⟨false, 2453896521809054593⟩, ⟨false, 2453896521809054593⟩⟩ ⟨⟨false, 2062688144790482164⟩, ⟨false, 2062688144790482164⟩⟩ ⟨⟨false, 16978513366445605⟩, ⟨false, 16978513366445605⟩⟩ ⟨⟨false, 139910304039516438⟩, ⟨false, 139910304039516438⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S02G0B0.lowPanels =
      [some ⟨⟨599, 5120⟩, ⟨7147, 25600⟩, [(⟨false, 17499206680648431⟩, ⟨false, 59361750113749783⟩), (⟨false, 16907653506361222⟩, ⟨false, 51637958531744338⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S02G0B0_low2 :
    evalSupportLowChunk16 [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ supCol3N6To7S02G0B0.c
      ⟨⟨false, 2453896521809054593⟩, ⟨false, 2453896521809054593⟩⟩ ⟨⟨false, 2062688144790482164⟩, ⟨false, 2062688144790482164⟩⟩ ⟨⟨false, 16978513366445605⟩, ⟨false, 16978513366445605⟩⟩ ⟨⟨false, 139910304039516438⟩, ⟨false, 139910304039516438⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S02G0B0.lowPanels =
      [some ⟨⟨7147, 25600⟩, ⟨17, 50⟩, [(⟨false, 4940119234581000⟩, ⟨false, 4356027477777852⟩), (⟨false, 3740919420261264⟩, ⟨false, 2910476884692914⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S02G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ supCol3N6To7S02G0B0.c
      ⟨⟨false, 2453896521809054593⟩, ⟨false, 2453896521809054593⟩⟩ ⟨⟨false, 2062688144790482164⟩, ⟨false, 2062688144790482164⟩⟩ ⟨⟨false, 16978513366445605⟩, ⟨false, 16978513366445605⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S02G0B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨29, 50⟩, [⟨false, 2213249354364339⟩, ⟨false, 1111680506375760⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S02G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ supCol3N6To7S02G0B0.c
      ⟨⟨false, 2453896521809054593⟩, ⟨false, 2453896521809054593⟩⟩ ⟨⟨false, 2062688144790482164⟩, ⟨false, 2062688144790482164⟩⟩ ⟨⟨false, 16978513366445605⟩, ⟨false, 16978513366445605⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S02G0B0.highPanels =
      [some ⟨⟨29, 50⟩, ⟨2785, 3584⟩, [⟨false, 4963939552186184⟩, ⟨false, 3420887709736272⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S02G0B0_high2 :
    evalSupportHighChunk16 [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ supCol3N6To7S02G0B0.c
      ⟨⟨false, 2453896521809054593⟩, ⟨false, 2453896521809054593⟩⟩ ⟨⟨false, 2062688144790482164⟩, ⟨false, 2062688144790482164⟩⟩ ⟨⟨false, 16978513366445605⟩, ⟨false, 16978513366445605⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S02G0B0.highPanels =
      [some ⟨⟨2785, 3584⟩, ⟨1023, 1024⟩, [⟨false, 15934844829760588⟩, ⟨false, 14626311116318773⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S02G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ ⟨939665951, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨84121, 100000⟩ ⟨1, 1⟩ supCol3N6To7S02G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨599, 5120⟩, [(⟨false, 3149099048295732⟩, ⟨false, 112906262808395903⟩), (⟨false, 3549583077816643⟩, ⟨false, 110947358482280319⟩)]⟩,
      some ⟨⟨599, 5120⟩, ⟨7147, 25600⟩, [(⟨false, 17499206680648431⟩, ⟨false, 59361750113749783⟩), (⟨false, 16907653506361222⟩, ⟨false, 51637958531744338⟩)]⟩,
      some ⟨⟨7147, 25600⟩, ⟨17, 50⟩, [(⟨false, 4940119234581000⟩, ⟨false, 4356027477777852⟩), (⟨false, 3740919420261264⟩, ⟨false, 2910476884692914⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨29, 50⟩, [⟨false, 2213249354364339⟩, ⟨false, 1111680506375760⟩]⟩,
      some ⟨⟨29, 50⟩, ⟨2785, 3584⟩, [⟨false, 4963939552186184⟩, ⟨false, 3420887709736272⟩]⟩,
      some ⟨⟨2785, 3584⟩, ⟨1023, 1024⟩, [⟨false, 15934844829760588⟩, ⟨false, 14626311116318773⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S02G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ ⟨939665951, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2453896521809054593⟩ ⟨84121, 100000⟩ ⟨1, 1⟩ supCol3N6To7S02G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S02G0B0_bds supCol3N6To7Sl02_a0_eq supCol3N6To7Sl02_endN_eq supCol3N6To7Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ supCol3N6To7S02G0B0.c ⟨⟨false, 2453896521809054593⟩, ⟨false, 2453896521809054593⟩⟩ ⟨⟨false, 2062688144790482164⟩, ⟨false, 2062688144790482164⟩⟩ ⟨⟨false, 16978513366445605⟩, ⟨false, 16978513366445605⟩⟩ ⟨⟨false, 139910304039516438⟩, ⟨false, 139910304039516438⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S02G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ supCol3N6To7S02G0B0.c ⟨⟨false, 2453896521809054593⟩, ⟨false, 2453896521809054593⟩⟩ ⟨⟨false, 2062688144790482164⟩, ⟨false, 2062688144790482164⟩⟩ ⟨⟨false, 16978513366445605⟩, ⟨false, 16978513366445605⟩⟩ ⟨⟨false, 139910304039516438⟩, ⟨false, 139910304039516438⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S02G0B0_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ supCol3N6To7S02G0B0.c ⟨⟨false, 2453896521809054593⟩, ⟨false, 2453896521809054593⟩⟩ ⟨⟨false, 2062688144790482164⟩, ⟨false, 2062688144790482164⟩⟩ ⟨⟨false, 16978513366445605⟩, ⟨false, 16978513366445605⟩⟩ ⟨⟨false, 139910304039516438⟩, ⟨false, 139910304039516438⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S02G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ supCol3N6To7S02G0B0.c ⟨⟨false, 2453896521809054593⟩, ⟨false, 2453896521809054593⟩⟩ ⟨⟨false, 2062688144790482164⟩, ⟨false, 2062688144790482164⟩⟩ ⟨⟨false, 16978513366445605⟩, ⟨false, 16978513366445605⟩⟩ ⟨⟨false, 139910304039516438⟩, ⟨false, 139910304039516438⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S02G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ supCol3N6To7S02G0B0.c ⟨⟨false, 2453896521809054593⟩, ⟨false, 2453896521809054593⟩⟩ ⟨⟨false, 2062688144790482164⟩, ⟨false, 2062688144790482164⟩⟩ ⟨⟨false, 16978513366445605⟩, ⟨false, 16978513366445605⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S02G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S02G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ supCol3N6To7S02G0B0.c ⟨⟨false, 2453896521809054593⟩, ⟨false, 2453896521809054593⟩⟩ ⟨⟨false, 2062688144790482164⟩, ⟨false, 2062688144790482164⟩⟩ ⟨⟨false, 16978513366445605⟩, ⟨false, 16978513366445605⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S02G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S02G0B0_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ supCol3N6To7S02G0B0.c ⟨⟨false, 2453896521809054593⟩, ⟨false, 2453896521809054593⟩⟩ ⟨⟨false, 2062688144790482164⟩, ⟨false, 2062688144790482164⟩⟩ ⟨⟨false, 16978513366445605⟩, ⟨false, 16978513366445605⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S02G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S02G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ supCol3N6To7S02G0B0.c ⟨⟨false, 2453896521809054593⟩, ⟨false, 2453896521809054593⟩⟩ ⟨⟨false, 2062688144790482164⟩, ⟨false, 2062688144790482164⟩⟩ ⟨⟨false, 16978513366445605⟩, ⟨false, 16978513366445605⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S02G0B0.highPanels))) = []))))))))
    supCol3N6To7S02G0B0_fin

private theorem supCol3N6To7S02G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨1899, 1600⟩ ⟨951, 800⟩ ⟨13, 5⟩ ⟨939665951, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2453896521809054593⟩ supCol3N6To7S02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S02G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S02G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S02G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip02_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip02 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip02_head supCol3N6To7Strip02_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S02G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S02G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
