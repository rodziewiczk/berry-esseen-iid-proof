module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Data

/-!
# Bounded-Support Prawitz Cover `6 ≤ n ≤ 7` on `[237/200, 7361/4000]` — Kernel Verification (Slice 08)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N6To7Sl08_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl08_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl08_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip26_dbase :
    computeStripDBaseHi supCol3N6To7Strip26.rhoLo supCol3N6To7Strip26.rhoHi supCol3N6To7Strip26.R
      supCol3N6To7Strip26.bRhoHiHi supCol3N6To7Strip26.bRhoLoHi supCol3N6To7Strip26.sRhoLo = some ⟨false, 3040996797682427603⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip26_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip26 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S26G0_head :
    checkSupportHGroupHeader ⟨7361, 4000⟩ supCol3N6To7S26G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S26G0B0_bds :
    computeSubcellBounds ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩ ⟨false, 3040996797682427603⟩
      ⟨2717, 5000⟩ ⟨1, 1⟩ supCol3N6To7S26G0B0 =
      some (⟨⟨false, 3040996797682427603⟩, ⟨false, 3040996797682427603⟩⟩, ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩, ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩, ⟨⟨false, 321426615372612568⟩, ⟨false, 321426615372612568⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S26G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N6To7S26G0B0.c
      ⟨⟨false, 3040996797682427603⟩, ⟨false, 3040996797682427603⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 321426615372612568⟩, ⟨false, 321426615372612568⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S26G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 62110249041403883⟩, ⟨false, 214182481052071373⟩), (⟨false, 61891575030233498⟩, ⟨false, 201830437441206719⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S26G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N6To7S26G0B0.c
      ⟨⟨false, 3040996797682427603⟩, ⟨false, 3040996797682427603⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S26G0B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨1853, 2304⟩, [⟨false, 37271041307812401⟩, ⟨false, 28180272995704530⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S26G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N6To7S26G0B0.c
      ⟨⟨false, 3040996797682427603⟩, ⟨false, 3040996797682427603⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S26G0B0.highPanels =
      [some ⟨⟨1853, 2304⟩, ⟨1023, 1024⟩, [⟨false, 15746381567343680⟩, ⟨false, 14910391195304616⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S26G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2717, 5000⟩ ⟨1, 1⟩ supCol3N6To7S26G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 62110249041403883⟩, ⟨false, 214182481052071373⟩), (⟨false, 61891575030233498⟩, ⟨false, 201830437441206719⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨1853, 2304⟩, [⟨false, 37271041307812401⟩, ⟨false, 28180272995704530⟩]⟩,
      some ⟨⟨1853, 2304⟩, ⟨1023, 1024⟩, [⟨false, 15746381567343680⟩, ⟨false, 14910391195304616⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S26G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3040996797682427603⟩ ⟨2717, 5000⟩ ⟨1, 1⟩ supCol3N6To7S26G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S26G0B0_bds supCol3N6To7Sl08_a0_eq supCol3N6To7Sl08_endN_eq supCol3N6To7Sl08_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N6To7S26G0B0.c ⟨⟨false, 3040996797682427603⟩, ⟨false, 3040996797682427603⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 321426615372612568⟩, ⟨false, 321426615372612568⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S26G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S26G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N6To7S26G0B0.c ⟨⟨false, 3040996797682427603⟩, ⟨false, 3040996797682427603⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 321426615372612568⟩, ⟨false, 321426615372612568⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S26G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N6To7S26G0B0.c ⟨⟨false, 3040996797682427603⟩, ⟨false, 3040996797682427603⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S26G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S26G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N6To7S26G0B0.c ⟨⟨false, 3040996797682427603⟩, ⟨false, 3040996797682427603⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S26G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S26G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N6To7S26G0B0.c ⟨⟨false, 3040996797682427603⟩, ⟨false, 3040996797682427603⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S26G0B0.highPanels))) = []))))))
    supCol3N6To7S26G0B0_fin

private theorem supCol3N6To7S26G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨14161, 8000⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3040996797682427603⟩ supCol3N6To7S26G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S26G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S26G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S26G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip26_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip26 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip26_head supCol3N6To7Strip26_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S26G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S26G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
