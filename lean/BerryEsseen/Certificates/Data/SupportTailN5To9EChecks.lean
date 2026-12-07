module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN5To9EData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `n = 9` on `[19/5, 4]` (`R = 73/10`) — Kernel Verification

Verifies all subcells, `h`-groups, `ρ`-strips, and full cover via modular 16-panel
C++ kernel definitional reduction (`prawitz_kernel_eq_rfl` / `prawitz_kernel_rfl`).
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN5To9E_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9E_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9E_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9EStrip00_dbase :
    computeStripDBaseHi supTailN5To9EStrip00.rhoLo supTailN5To9EStrip00.rhoHi supTailN5To9EStrip00.R
      supTailN5To9EStrip00.bRhoHiHi supTailN5To9EStrip00.bRhoLoHi supTailN5To9EStrip00.sRhoLo = some ⟨false, 5411229330053238342⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9EStrip00_head :
    checkSupportStripHeader [9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9EStrip00 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9ES00G0_head :
    checkSupportHGroupHeader ⟨4, 1⟩ supTailN5To9ES00G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9ES00G0B0_bds :
    computeSubcellBounds ⟨19, 5⟩ ⟨4, 1⟩ ⟨73, 10⟩ ⟨224744871, 500000000⟩ ⟨false, 5411229330053238342⟩
      ⟨1, 4⟩ ⟨1, 1⟩ supTailN5To9ES00G0B0 =
      some (⟨⟨false, 5411229330053238342⟩, ⟨false, 5411229330053238342⟩⟩, ⟨⟨false, 31700907063209034919⟩, ⟨false, 31700907063209034919⟩⟩, ⟨⟨false, 505939072986869170⟩, ⟨false, 505939072986869170⟩⟩, ⟨⟨false, 763746055484029700⟩, ⟨false, 763746055484029700⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9ES00G0B0_low0 :
    evalSupportLowChunk16 [9] ⟨19, 5⟩ ⟨4, 1⟩ ⟨73, 10⟩ supTailN5To9ES00G0B0.c
      ⟨⟨false, 5411229330053238342⟩, ⟨false, 5411229330053238342⟩⟩ ⟨⟨false, 31700907063209034919⟩, ⟨false, 31700907063209034919⟩⟩ ⟨⟨false, 505939072986869170⟩, ⟨false, 505939072986869170⟩⟩ ⟨⟨false, 763746055484029700⟩, ⟨false, 763746055484029700⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9ES00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨23, 50⟩, [(⟨false, 98878408918426052⟩, ⟨false, 295629462678466361⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9ES00G0B0_high0 :
    evalSupportHighChunk16 [9] ⟨19, 5⟩ ⟨4, 1⟩ ⟨73, 10⟩ supTailN5To9ES00G0B0.c
      ⟨⟨false, 5411229330053238342⟩, ⟨false, 5411229330053238342⟩⟩ ⟨⟨false, 31700907063209034919⟩, ⟨false, 31700907063209034919⟩⟩ ⟨⟨false, 505939072986869170⟩, ⟨false, 505939072986869170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9ES00G0B0.highPanels =
      [some ⟨⟨23, 50⟩, ⟨7915, 9216⟩, [⟨false, 84212138345436546⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9ES00G0B0_high1 :
    evalSupportHighChunk16 [9] ⟨19, 5⟩ ⟨4, 1⟩ ⟨73, 10⟩ supTailN5To9ES00G0B0.c
      ⟨⟨false, 5411229330053238342⟩, ⟨false, 5411229330053238342⟩⟩ ⟨⟨false, 31700907063209034919⟩, ⟨false, 31700907063209034919⟩⟩ ⟨⟨false, 505939072986869170⟩, ⟨false, 505939072986869170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN5To9ES00G0B0.highPanels =
      [some ⟨⟨7915, 9216⟩, ⟨1023, 1024⟩, [⟨false, 9638509651332366⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9ES00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [9] ⟨19, 5⟩ ⟨4, 1⟩ ⟨73, 10⟩ ⟨224744871, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨1, 4⟩ ⟨1, 1⟩ supTailN5To9ES00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨23, 50⟩, [(⟨false, 98878408918426052⟩, ⟨false, 295629462678466361⟩)]⟩]
      [some ⟨⟨23, 50⟩, ⟨7915, 9216⟩, [⟨false, 84212138345436546⟩]⟩,
      some ⟨⟨7915, 9216⟩, ⟨1023, 1024⟩, [⟨false, 9638509651332366⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9ES00G0B0_ok :
    checkSupportSubcellSpec [9] ⟨19, 5⟩ ⟨4, 1⟩ ⟨73, 10⟩ ⟨224744871, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5411229330053238342⟩ ⟨1, 4⟩ ⟨1, 1⟩ supTailN5To9ES00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN5To9ES00G0B0_bds supTailN5To9E_a0_eq supTailN5To9E_endN_eq supTailN5To9E_endH_eq
    (Eq.trans (evalSupportLowChunks_step [9] ⟨19, 5⟩ ⟨4, 1⟩ ⟨73, 10⟩ supTailN5To9ES00G0B0.c ⟨⟨false, 5411229330053238342⟩, ⟨false, 5411229330053238342⟩⟩ ⟨⟨false, 31700907063209034919⟩, ⟨false, 31700907063209034919⟩⟩ ⟨⟨false, 505939072986869170⟩, ⟨false, 505939072986869170⟩⟩ ⟨⟨false, 763746055484029700⟩, ⟨false, 763746055484029700⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9ES00G0B0.lowPanels)) (congrArg₂ List.append supTailN5To9ES00G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [9] ⟨19, 5⟩ ⟨4, 1⟩ ⟨73, 10⟩ supTailN5To9ES00G0B0.c ⟨⟨false, 5411229330053238342⟩, ⟨false, 5411229330053238342⟩⟩ ⟨⟨false, 31700907063209034919⟩, ⟨false, 31700907063209034919⟩⟩ ⟨⟨false, 505939072986869170⟩, ⟨false, 505939072986869170⟩⟩ ⟨⟨false, 763746055484029700⟩, ⟨false, 763746055484029700⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN5To9ES00G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [9] ⟨19, 5⟩ ⟨4, 1⟩ ⟨73, 10⟩ supTailN5To9ES00G0B0.c ⟨⟨false, 5411229330053238342⟩, ⟨false, 5411229330053238342⟩⟩ ⟨⟨false, 31700907063209034919⟩, ⟨false, 31700907063209034919⟩⟩ ⟨⟨false, 505939072986869170⟩, ⟨false, 505939072986869170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9ES00G0B0.highPanels)) (congrArg₂ List.append supTailN5To9ES00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [9] ⟨19, 5⟩ ⟨4, 1⟩ ⟨73, 10⟩ supTailN5To9ES00G0B0.c ⟨⟨false, 5411229330053238342⟩, ⟨false, 5411229330053238342⟩⟩ ⟨⟨false, 31700907063209034919⟩, ⟨false, 31700907063209034919⟩⟩ ⟨⟨false, 505939072986869170⟩, ⟨false, 505939072986869170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN5To9ES00G0B0.highPanels)) (congrArg₂ List.append supTailN5To9ES00G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [9] ⟨19, 5⟩ ⟨4, 1⟩ ⟨73, 10⟩ supTailN5To9ES00G0B0.c ⟨⟨false, 5411229330053238342⟩, ⟨false, 5411229330053238342⟩⟩ ⟨⟨false, 31700907063209034919⟩, ⟨false, 31700907063209034919⟩⟩ ⟨⟨false, 505939072986869170⟩, ⟨false, 505939072986869170⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN5To9ES00G0B0.highPanels))) = []))))))
    supTailN5To9ES00G0B0_fin

private theorem supTailN5To9ES00G0_ok :
    checkSupportHGroupSpec [9] ⟨19, 5⟩ ⟨4, 1⟩ ⟨73, 10⟩ ⟨224744871, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5411229330053238342⟩ supTailN5To9ES00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN5To9ES00G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN5To9ES00G0B0] at hsc
  cases hsc with
  | head => exact supTailN5To9ES00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN5To9EStrip00_ok :
    checkSupportStripSpec [9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9EStrip00 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN5To9EStrip00_head supTailN5To9EStrip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN5To9ES00G0] at hgrp
  cases hgrp with
  | head => exact supTailN5To9ES00G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN5To9ECover_head :
    checkSupportCoverHeader supTailN5To9ECover = true := by
  prawitz_kernel_rfl

theorem supTailN5To9ECover_ok :
    checkSupportCoverSpec supTailN5To9ECover = true := by
  refine checkSupportCoverSpec_of_strips supTailN5To9ECover_head ?_
  intro strip hstrip
  change strip ∈ [supTailN5To9EStrip00] at hstrip
  cases hstrip with
  | head => exact supTailN5To9EStrip00_ok
  | tail _ hstrip =>
    nomatch hstrip

end BerryEsseen
