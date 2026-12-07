module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN5To9CData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `7 ≤ n ≤ 9` on `[33/10, 71/20]` (`R = 33/5`) — Kernel Verification

Verifies all subcells, `h`-groups, `ρ`-strips, and full cover via modular 16-panel
C++ kernel definitional reduction (`prawitz_kernel_eq_rfl` / `prawitz_kernel_rfl`).
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN5To9C_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9C_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9C_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9CStrip00_dbase :
    computeStripDBaseHi supTailN5To9CStrip00.rhoLo supTailN5To9CStrip00.rhoHi supTailN5To9CStrip00.R
      supTailN5To9CStrip00.bRhoHiHi supTailN5To9CStrip00.bRhoLoHi supTailN5To9CStrip00.sRhoLo = some ⟨false, 4917821765906764266⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9CStrip00_head :
    checkSupportStripHeader [7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9CStrip00 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9CS00G0_head :
    checkSupportHGroupHeader ⟨71, 20⟩ supTailN5To9CS00G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9CS00G0B0_bds :
    computeSubcellBounds ⟨33, 10⟩ ⟨71, 20⟩ ⟨33, 5⟩ ⟨494498843, 1000000000⟩ ⟨false, 4917821765906764266⟩
      ⟨28169, 100000⟩ ⟨1, 1⟩ supTailN5To9CS00G0B0 =
      some (⟨⟨false, 4917821765906764266⟩, ⟨false, 4917821765906764266⟩⟩, ⟨⟨false, 25070034542710125586⟩, ⟨false, 25070034542710125586⟩⟩, ⟨⟨false, 395771399925314058⟩, ⟨false, 395771399925314058⟩⟩, ⟨⟨false, 675494898487213780⟩, ⟨false, 675494898487213780⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9CS00G0B0_low0 :
    evalSupportLowChunk16 [7, 8, 9] ⟨33, 10⟩ ⟨71, 20⟩ ⟨33, 5⟩ supTailN5To9CS00G0B0.c
      ⟨⟨false, 4917821765906764266⟩, ⟨false, 4917821765906764266⟩⟩ ⟨⟨false, 25070034542710125586⟩, ⟨false, 25070034542710125586⟩⟩ ⟨⟨false, 395771399925314058⟩, ⟨false, 395771399925314058⟩⟩ ⟨⟨false, 675494898487213780⟩, ⟨false, 675494898487213780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9CS00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨11, 25⟩, [(⟨false, 84530454268628162⟩, ⟨false, 296914727085963257⟩), (⟨false, 89740795251154793⟩, ⟨false, 286174332036612673⟩), (⟨false, 93954609059108295⟩, ⟨false, 276324131190271635⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9CS00G0B0_high0 :
    evalSupportHighChunk16 [7, 8, 9] ⟨33, 10⟩ ⟨71, 20⟩ ⟨33, 5⟩ supTailN5To9CS00G0B0.c
      ⟨⟨false, 4917821765906764266⟩, ⟨false, 4917821765906764266⟩⟩ ⟨⟨false, 25070034542710125586⟩, ⟨false, 25070034542710125586⟩⟩ ⟨⟨false, 395771399925314058⟩, ⟨false, 395771399925314058⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9CS00G0B0.highPanels =
      [some ⟨⟨11, 25⟩, ⟨949, 1152⟩, [⟨false, 89691362851165645⟩, ⟨false, 81107826442345647⟩, ⟨false, 73368315969032855⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9CS00G0B0_high1 :
    evalSupportHighChunk16 [7, 8, 9] ⟨33, 10⟩ ⟨71, 20⟩ ⟨33, 5⟩ supTailN5To9CS00G0B0.c
      ⟨⟨false, 4917821765906764266⟩, ⟨false, 4917821765906764266⟩⟩ ⟨⟨false, 25070034542710125586⟩, ⟨false, 25070034542710125586⟩⟩ ⟨⟨false, 395771399925314058⟩, ⟨false, 395771399925314058⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN5To9CS00G0B0.highPanels =
      [some ⟨⟨949, 1152⟩, ⟨1023, 1024⟩, [⟨false, 14481296979177378⟩, ⟨false, 14040345000998587⟩, ⟨false, 13614761619211564⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9CS00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [7, 8, 9] ⟨33, 10⟩ ⟨71, 20⟩ ⟨33, 5⟩ ⟨494498843, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨28169, 100000⟩ ⟨1, 1⟩ supTailN5To9CS00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨11, 25⟩, [(⟨false, 84530454268628162⟩, ⟨false, 296914727085963257⟩), (⟨false, 89740795251154793⟩, ⟨false, 286174332036612673⟩), (⟨false, 93954609059108295⟩, ⟨false, 276324131190271635⟩)]⟩]
      [some ⟨⟨11, 25⟩, ⟨949, 1152⟩, [⟨false, 89691362851165645⟩, ⟨false, 81107826442345647⟩, ⟨false, 73368315969032855⟩]⟩,
      some ⟨⟨949, 1152⟩, ⟨1023, 1024⟩, [⟨false, 14481296979177378⟩, ⟨false, 14040345000998587⟩, ⟨false, 13614761619211564⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9CS00G0B0_ok :
    checkSupportSubcellSpec [7, 8, 9] ⟨33, 10⟩ ⟨71, 20⟩ ⟨33, 5⟩ ⟨494498843, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4917821765906764266⟩ ⟨28169, 100000⟩ ⟨1, 1⟩ supTailN5To9CS00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN5To9CS00G0B0_bds supTailN5To9C_a0_eq supTailN5To9C_endN_eq supTailN5To9C_endH_eq
    (Eq.trans (evalSupportLowChunks_step [7, 8, 9] ⟨33, 10⟩ ⟨71, 20⟩ ⟨33, 5⟩ supTailN5To9CS00G0B0.c ⟨⟨false, 4917821765906764266⟩, ⟨false, 4917821765906764266⟩⟩ ⟨⟨false, 25070034542710125586⟩, ⟨false, 25070034542710125586⟩⟩ ⟨⟨false, 395771399925314058⟩, ⟨false, 395771399925314058⟩⟩ ⟨⟨false, 675494898487213780⟩, ⟨false, 675494898487213780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9CS00G0B0.lowPanels)) (congrArg₂ List.append supTailN5To9CS00G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [7, 8, 9] ⟨33, 10⟩ ⟨71, 20⟩ ⟨33, 5⟩ supTailN5To9CS00G0B0.c ⟨⟨false, 4917821765906764266⟩, ⟨false, 4917821765906764266⟩⟩ ⟨⟨false, 25070034542710125586⟩, ⟨false, 25070034542710125586⟩⟩ ⟨⟨false, 395771399925314058⟩, ⟨false, 395771399925314058⟩⟩ ⟨⟨false, 675494898487213780⟩, ⟨false, 675494898487213780⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN5To9CS00G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [7, 8, 9] ⟨33, 10⟩ ⟨71, 20⟩ ⟨33, 5⟩ supTailN5To9CS00G0B0.c ⟨⟨false, 4917821765906764266⟩, ⟨false, 4917821765906764266⟩⟩ ⟨⟨false, 25070034542710125586⟩, ⟨false, 25070034542710125586⟩⟩ ⟨⟨false, 395771399925314058⟩, ⟨false, 395771399925314058⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9CS00G0B0.highPanels)) (congrArg₂ List.append supTailN5To9CS00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [7, 8, 9] ⟨33, 10⟩ ⟨71, 20⟩ ⟨33, 5⟩ supTailN5To9CS00G0B0.c ⟨⟨false, 4917821765906764266⟩, ⟨false, 4917821765906764266⟩⟩ ⟨⟨false, 25070034542710125586⟩, ⟨false, 25070034542710125586⟩⟩ ⟨⟨false, 395771399925314058⟩, ⟨false, 395771399925314058⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN5To9CS00G0B0.highPanels)) (congrArg₂ List.append supTailN5To9CS00G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [7, 8, 9] ⟨33, 10⟩ ⟨71, 20⟩ ⟨33, 5⟩ supTailN5To9CS00G0B0.c ⟨⟨false, 4917821765906764266⟩, ⟨false, 4917821765906764266⟩⟩ ⟨⟨false, 25070034542710125586⟩, ⟨false, 25070034542710125586⟩⟩ ⟨⟨false, 395771399925314058⟩, ⟨false, 395771399925314058⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN5To9CS00G0B0.highPanels))) = []))))))
    supTailN5To9CS00G0B0_fin

private theorem supTailN5To9CS00G0_ok :
    checkSupportHGroupSpec [7, 8, 9] ⟨33, 10⟩ ⟨71, 20⟩ ⟨33, 5⟩ ⟨494498843, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4917821765906764266⟩ supTailN5To9CS00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN5To9CS00G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN5To9CS00G0B0] at hsc
  cases hsc with
  | head => exact supTailN5To9CS00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN5To9CStrip00_ok :
    checkSupportStripSpec [7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9CStrip00 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN5To9CStrip00_head supTailN5To9CStrip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN5To9CS00G0] at hgrp
  cases hgrp with
  | head => exact supTailN5To9CS00G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN5To9CCover_head :
    checkSupportCoverHeader supTailN5To9CCover = true := by
  prawitz_kernel_rfl

theorem supTailN5To9CCover_ok :
    checkSupportCoverSpec supTailN5To9CCover = true := by
  refine checkSupportCoverSpec_of_strips supTailN5To9CCover_head ?_
  intro strip hstrip
  change strip ∈ [supTailN5To9CStrip00] at hstrip
  cases hstrip with
  | head => exact supTailN5To9CStrip00_ok
  | tail _ hstrip =>
    nomatch hstrip

end BerryEsseen
