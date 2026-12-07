module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN5To9BData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `6 ≤ n ≤ 9` on `[3, 33/10]` (`R = 31/5`) — Kernel Verification

Verifies all subcells, `h`-groups, `ρ`-strips, and full cover via modular 16-panel
C++ kernel definitional reduction (`prawitz_kernel_eq_rfl` / `prawitz_kernel_rfl`).
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN5To9B_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9B_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9B_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9BStrip00_dbase :
    computeStripDBaseHi supTailN5To9BStrip00.rhoLo supTailN5To9BStrip00.rhoHi supTailN5To9BStrip00.R
      supTailN5To9BStrip00.bRhoHiHi supTailN5To9BStrip00.bRhoLoHi supTailN5To9BStrip00.sRhoLo = some ⟨false, 4652596257362819097⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9BStrip00_head :
    checkSupportStripHeader [6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9BStrip00 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9BS00G0_head :
    checkSupportHGroupHeader ⟨33, 10⟩ supTailN5To9BS00G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9BS00G0B0_bds :
    computeSubcellBounds ⟨3, 1⟩ ⟨33, 10⟩ ⟨31, 5⟩ ⟨523131381, 1000000000⟩ ⟨false, 4652596257362819097⟩
      ⟨30303, 100000⟩ ⟨1, 1⟩ supTailN5To9BS00G0B0 =
      some (⟨⟨false, 4652596257362819097⟩, ⟨false, 4652596257362819097⟩⟩, ⟨⟨false, 21670106107186485671⟩, ⟨false, 21670106107186485671⟩⟩, ⟨⟨false, 339994423870642536⟩, ⟨false, 339994423870642536⟩⟩, ⟨⟨false, 626088558214314665⟩, ⟨false, 626088558214314665⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9BS00G0B0_low0 :
    evalSupportLowChunk16 [6, 7, 8, 9] ⟨3, 1⟩ ⟨33, 10⟩ ⟨31, 5⟩ supTailN5To9BS00G0B0.c
      ⟨⟨false, 4652596257362819097⟩, ⟨false, 4652596257362819097⟩⟩ ⟨⟨false, 21670106107186485671⟩, ⟨false, 21670106107186485671⟩⟩ ⟨⟨false, 339994423870642536⟩, ⟨false, 339994423870642536⟩⟩ ⟨⟨false, 626088558214314665⟩, ⟨false, 626088558214314665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9BS00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨21, 50⟩, [(⟨false, 75143822451212032⟩, ⟨false, 293460726515205959⟩), (⟨false, 80934115701740793⟩, ⟨false, 281878447176411045⟩), (⟨false, 85565700899326503⟩, ⟨false, 271319839953122242⟩), (⟨false, 89231424329412550⟩, ⟨false, 261670915601949730⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9BS00G0B0_high0 :
    evalSupportHighChunk16 [6, 7, 8, 9] ⟨3, 1⟩ ⟨33, 10⟩ ⟨31, 5⟩ supTailN5To9BS00G0B0.c
      ⟨⟨false, 4652596257362819097⟩, ⟨false, 4652596257362819097⟩⟩ ⟨⟨false, 21670106107186485671⟩, ⟨false, 21670106107186485671⟩⟩ ⟨⟨false, 339994423870642536⟩, ⟨false, 339994423870642536⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN5To9BS00G0B0.highPanels =
      [some ⟨⟨21, 50⟩, ⟨875, 1024⟩, [⟨false, 105289544944398570⟩, ⟨false, 94392641867133842⟩, ⟨false, 84678525796761618⟩, ⟨false, 76015370943550802⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9BS00G0B0_high1 :
    evalSupportHighChunk16 [6, 7, 8, 9] ⟨3, 1⟩ ⟨33, 10⟩ ⟨31, 5⟩ supTailN5To9BS00G0B0.c
      ⟨⟨false, 4652596257362819097⟩, ⟨false, 4652596257362819097⟩⟩ ⟨⟨false, 21670106107186485671⟩, ⟨false, 21670106107186485671⟩⟩ ⟨⟨false, 339994423870642536⟩, ⟨false, 339994423870642536⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN5To9BS00G0B0.highPanels =
      [some ⟨⟨875, 1024⟩, ⟨1023, 1024⟩, [⟨false, 10600924103929358⟩, ⟨false, 10348357652119472⟩, ⟨false, 10102721467113563⟩, ⟨false, 9863810121733593⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN5To9BS00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7, 8, 9] ⟨3, 1⟩ ⟨33, 10⟩ ⟨31, 5⟩ ⟨523131381, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨30303, 100000⟩ ⟨1, 1⟩ supTailN5To9BS00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨21, 50⟩, [(⟨false, 75143822451212032⟩, ⟨false, 293460726515205959⟩), (⟨false, 80934115701740793⟩, ⟨false, 281878447176411045⟩), (⟨false, 85565700899326503⟩, ⟨false, 271319839953122242⟩), (⟨false, 89231424329412550⟩, ⟨false, 261670915601949730⟩)]⟩]
      [some ⟨⟨21, 50⟩, ⟨875, 1024⟩, [⟨false, 105289544944398570⟩, ⟨false, 94392641867133842⟩, ⟨false, 84678525796761618⟩, ⟨false, 76015370943550802⟩]⟩,
      some ⟨⟨875, 1024⟩, ⟨1023, 1024⟩, [⟨false, 10600924103929358⟩, ⟨false, 10348357652119472⟩, ⟨false, 10102721467113563⟩, ⟨false, 9863810121733593⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9BS00G0B0_ok :
    checkSupportSubcellSpec [6, 7, 8, 9] ⟨3, 1⟩ ⟨33, 10⟩ ⟨31, 5⟩ ⟨523131381, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4652596257362819097⟩ ⟨30303, 100000⟩ ⟨1, 1⟩ supTailN5To9BS00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN5To9BS00G0B0_bds supTailN5To9B_a0_eq supTailN5To9B_endN_eq supTailN5To9B_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7, 8, 9] ⟨3, 1⟩ ⟨33, 10⟩ ⟨31, 5⟩ supTailN5To9BS00G0B0.c ⟨⟨false, 4652596257362819097⟩, ⟨false, 4652596257362819097⟩⟩ ⟨⟨false, 21670106107186485671⟩, ⟨false, 21670106107186485671⟩⟩ ⟨⟨false, 339994423870642536⟩, ⟨false, 339994423870642536⟩⟩ ⟨⟨false, 626088558214314665⟩, ⟨false, 626088558214314665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9BS00G0B0.lowPanels)) (congrArg₂ List.append supTailN5To9BS00G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7, 8, 9] ⟨3, 1⟩ ⟨33, 10⟩ ⟨31, 5⟩ supTailN5To9BS00G0B0.c ⟨⟨false, 4652596257362819097⟩, ⟨false, 4652596257362819097⟩⟩ ⟨⟨false, 21670106107186485671⟩, ⟨false, 21670106107186485671⟩⟩ ⟨⟨false, 339994423870642536⟩, ⟨false, 339994423870642536⟩⟩ ⟨⟨false, 626088558214314665⟩, ⟨false, 626088558214314665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN5To9BS00G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7, 8, 9] ⟨3, 1⟩ ⟨33, 10⟩ ⟨31, 5⟩ supTailN5To9BS00G0B0.c ⟨⟨false, 4652596257362819097⟩, ⟨false, 4652596257362819097⟩⟩ ⟨⟨false, 21670106107186485671⟩, ⟨false, 21670106107186485671⟩⟩ ⟨⟨false, 339994423870642536⟩, ⟨false, 339994423870642536⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN5To9BS00G0B0.highPanels)) (congrArg₂ List.append supTailN5To9BS00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7, 8, 9] ⟨3, 1⟩ ⟨33, 10⟩ ⟨31, 5⟩ supTailN5To9BS00G0B0.c ⟨⟨false, 4652596257362819097⟩, ⟨false, 4652596257362819097⟩⟩ ⟨⟨false, 21670106107186485671⟩, ⟨false, 21670106107186485671⟩⟩ ⟨⟨false, 339994423870642536⟩, ⟨false, 339994423870642536⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN5To9BS00G0B0.highPanels)) (congrArg₂ List.append supTailN5To9BS00G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7, 8, 9] ⟨3, 1⟩ ⟨33, 10⟩ ⟨31, 5⟩ supTailN5To9BS00G0B0.c ⟨⟨false, 4652596257362819097⟩, ⟨false, 4652596257362819097⟩⟩ ⟨⟨false, 21670106107186485671⟩, ⟨false, 21670106107186485671⟩⟩ ⟨⟨false, 339994423870642536⟩, ⟨false, 339994423870642536⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN5To9BS00G0B0.highPanels))) = []))))))
    supTailN5To9BS00G0B0_fin

private theorem supTailN5To9BS00G0_ok :
    checkSupportHGroupSpec [6, 7, 8, 9] ⟨3, 1⟩ ⟨33, 10⟩ ⟨31, 5⟩ ⟨523131381, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4652596257362819097⟩ supTailN5To9BS00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN5To9BS00G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN5To9BS00G0B0] at hsc
  cases hsc with
  | head => exact supTailN5To9BS00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN5To9BStrip00_ok :
    checkSupportStripSpec [6, 7, 8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN5To9BStrip00 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN5To9BStrip00_head supTailN5To9BStrip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN5To9BS00G0] at hgrp
  cases hgrp with
  | head => exact supTailN5To9BS00G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN5To9BCover_head :
    checkSupportCoverHeader supTailN5To9BCover = true := by
  prawitz_kernel_rfl

theorem supTailN5To9BCover_ok :
    checkSupportCoverSpec supTailN5To9BCover = true := by
  refine checkSupportCoverSpec_of_strips supTailN5To9BCover_head ?_
  intro strip hstrip
  change strip ∈ [supTailN5To9BStrip00] at hstrip
  cases hstrip with
  | head => exact supTailN5To9BStrip00_ok
  | tail _ hstrip =>
    nomatch hstrip

end BerryEsseen
