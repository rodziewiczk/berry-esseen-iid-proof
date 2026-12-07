module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 15)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl15_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl15_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl15_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip15_dbase :
    computeStripDBaseHi supCol3N5Strip15.rhoLo supCol3N5Strip15.rhoHi supCol3N5Strip15.R
      supCol3N5Strip15.bRhoHiHi supCol3N5Strip15.bRhoLoHi supCol3N5Strip15.sRhoLo = some ⟨false, 2475449008137717079⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip15_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip15 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S15G0_head :
    checkSupportHGroupHeader ⟨389, 320⟩ supCol3N5S15G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S15G0B0_bds :
    computeSubcellBounds ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ ⟨931484753, 1000000000⟩ ⟨false, 2475449008137717079⟩
      ⟨41131, 50000⟩ ⟨1, 1⟩ supCol3N5S15G0B0 =
      some (⟨⟨false, 2475449008137717079⟩, ⟨false, 2475449008137717079⟩⟩, ⟨⟨false, 2192224454485503070⟩, ⟨false, 2192224454485503070⟩⟩, ⟨⟨false, 19538185896682349⟩, ⟨false, 19538185896682349⟩⟩, ⟨⟨false, 150086623925289530⟩, ⟨false, 150086623925289530⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S15G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ supCol3N5S15G0B0.c
      ⟨⟨false, 2475449008137717079⟩, ⟨false, 2475449008137717079⟩⟩ ⟨⟨false, 2192224454485503070⟩, ⟨false, 2192224454485503070⟩⟩ ⟨⟨false, 19538185896682349⟩, ⟨false, 19538185896682349⟩⟩ ⟨⟨false, 150086623925289530⟩, ⟨false, 150086623925289530⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S15G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1901, 12800⟩, [(⟨false, 5043076625747415⟩, ⟨false, 137882283849065344⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S15G0B0_low1 :
    evalSupportLowChunk16 [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ supCol3N5S15G0B0.c
      ⟨⟨false, 2475449008137717079⟩, ⟨false, 2475449008137717079⟩⟩ ⟨⟨false, 2192224454485503070⟩, ⟨false, 2192224454485503070⟩⟩ ⟨⟨false, 19538185896682349⟩, ⟨false, 19538185896682349⟩⟩ ⟨⟨false, 150086623925289530⟩, ⟨false, 150086623925289530⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S15G0B0.lowPanels =
      [some ⟨⟨1901, 12800⟩, ⟨4169, 12800⟩, [(⟨false, 20853652638048525⟩, ⟨false, 56021176073097879⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S15G0B0_low2 :
    evalSupportLowChunk16 [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ supCol3N5S15G0B0.c
      ⟨⟨false, 2475449008137717079⟩, ⟨false, 2475449008137717079⟩⟩ ⟨⟨false, 2192224454485503070⟩, ⟨false, 2192224454485503070⟩⟩ ⟨⟨false, 19538185896682349⟩, ⟨false, 19538185896682349⟩⟩ ⟨⟨false, 150086623925289530⟩, ⟨false, 150086623925289530⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S15G0B0.lowPanels =
      [some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 3910040054317211⟩, ⟨false, 3118576909102317⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S15G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ supCol3N5S15G0B0.c
      ⟨⟨false, 2475449008137717079⟩, ⟨false, 2475449008137717079⟩⟩ ⟨⟨false, 2192224454485503070⟩, ⟨false, 2192224454485503070⟩⟩ ⟨⟨false, 19538185896682349⟩, ⟨false, 19538185896682349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S15G0B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨1463, 2400⟩, [⟨false, 4040872407151130⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S15G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ supCol3N5S15G0B0.c
      ⟨⟨false, 2475449008137717079⟩, ⟨false, 2475449008137717079⟩⟩ ⟨⟨false, 2192224454485503070⟩, ⟨false, 2192224454485503070⟩⟩ ⟨⟨false, 19538185896682349⟩, ⟨false, 19538185896682349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S15G0B0.highPanels =
      [some ⟨⟨1463, 2400⟩, ⟨6631, 7168⟩, [⟨false, 18275572391646662⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S15G0B0_high2 :
    evalSupportHighChunk16 [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ supCol3N5S15G0B0.c
      ⟨⟨false, 2475449008137717079⟩, ⟨false, 2475449008137717079⟩⟩ ⟨⟨false, 2192224454485503070⟩, ⟨false, 2192224454485503070⟩⟩ ⟨⟨false, 19538185896682349⟩, ⟨false, 19538185896682349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S15G0B0.highPanels =
      [some ⟨⟨6631, 7168⟩, ⟨1023, 1024⟩, [⟨false, 2886334046472967⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S15G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ ⟨931484753, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨41131, 50000⟩ ⟨1, 1⟩ supCol3N5S15G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1901, 12800⟩, [(⟨false, 5043076625747415⟩, ⟨false, 137882283849065344⟩)]⟩,
      some ⟨⟨1901, 12800⟩, ⟨4169, 12800⟩, [(⟨false, 20853652638048525⟩, ⟨false, 56021176073097879⟩)]⟩,
      some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 3910040054317211⟩, ⟨false, 3118576909102317⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨1463, 2400⟩, [⟨false, 4040872407151130⟩]⟩,
      some ⟨⟨1463, 2400⟩, ⟨6631, 7168⟩, [⟨false, 18275572391646662⟩]⟩,
      some ⟨⟨6631, 7168⟩, ⟨1023, 1024⟩, [⟨false, 2886334046472967⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S15G0B0_ok :
    checkSupportSubcellSpec [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ ⟨931484753, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2475449008137717079⟩ ⟨41131, 50000⟩ ⟨1, 1⟩ supCol3N5S15G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S15G0B0_bds supCol3N5Sl15_a0_eq supCol3N5Sl15_endN_eq supCol3N5Sl15_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ supCol3N5S15G0B0.c ⟨⟨false, 2475449008137717079⟩, ⟨false, 2475449008137717079⟩⟩ ⟨⟨false, 2192224454485503070⟩, ⟨false, 2192224454485503070⟩⟩ ⟨⟨false, 19538185896682349⟩, ⟨false, 19538185896682349⟩⟩ ⟨⟨false, 150086623925289530⟩, ⟨false, 150086623925289530⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S15G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S15G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ supCol3N5S15G0B0.c ⟨⟨false, 2475449008137717079⟩, ⟨false, 2475449008137717079⟩⟩ ⟨⟨false, 2192224454485503070⟩, ⟨false, 2192224454485503070⟩⟩ ⟨⟨false, 19538185896682349⟩, ⟨false, 19538185896682349⟩⟩ ⟨⟨false, 150086623925289530⟩, ⟨false, 150086623925289530⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S15G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S15G0B0_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ supCol3N5S15G0B0.c ⟨⟨false, 2475449008137717079⟩, ⟨false, 2475449008137717079⟩⟩ ⟨⟨false, 2192224454485503070⟩, ⟨false, 2192224454485503070⟩⟩ ⟨⟨false, 19538185896682349⟩, ⟨false, 19538185896682349⟩⟩ ⟨⟨false, 150086623925289530⟩, ⟨false, 150086623925289530⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S15G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S15G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ supCol3N5S15G0B0.c ⟨⟨false, 2475449008137717079⟩, ⟨false, 2475449008137717079⟩⟩ ⟨⟨false, 2192224454485503070⟩, ⟨false, 2192224454485503070⟩⟩ ⟨⟨false, 19538185896682349⟩, ⟨false, 19538185896682349⟩⟩ ⟨⟨false, 150086623925289530⟩, ⟨false, 150086623925289530⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S15G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ supCol3N5S15G0B0.c ⟨⟨false, 2475449008137717079⟩, ⟨false, 2475449008137717079⟩⟩ ⟨⟨false, 2192224454485503070⟩, ⟨false, 2192224454485503070⟩⟩ ⟨⟨false, 19538185896682349⟩, ⟨false, 19538185896682349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S15G0B0.highPanels)) (congrArg₂ List.append supCol3N5S15G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ supCol3N5S15G0B0.c ⟨⟨false, 2475449008137717079⟩, ⟨false, 2475449008137717079⟩⟩ ⟨⟨false, 2192224454485503070⟩, ⟨false, 2192224454485503070⟩⟩ ⟨⟨false, 19538185896682349⟩, ⟨false, 19538185896682349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S15G0B0.highPanels)) (congrArg₂ List.append supCol3N5S15G0B0_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ supCol3N5S15G0B0.c ⟨⟨false, 2475449008137717079⟩, ⟨false, 2475449008137717079⟩⟩ ⟨⟨false, 2192224454485503070⟩, ⟨false, 2192224454485503070⟩⟩ ⟨⟨false, 19538185896682349⟩, ⟨false, 19538185896682349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S15G0B0.highPanels)) (congrArg₂ List.append supCol3N5S15G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ supCol3N5S15G0B0.c ⟨⟨false, 2475449008137717079⟩, ⟨false, 2475449008137717079⟩⟩ ⟨⟨false, 2192224454485503070⟩, ⟨false, 2192224454485503070⟩⟩ ⟨⟨false, 19538185896682349⟩, ⟨false, 19538185896682349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S15G0B0.highPanels))) = []))))))))
    supCol3N5S15G0B0_fin

private theorem supCol3N5S15G0_ok :
    checkSupportHGroupSpec [5] ⟨777, 640⟩ ⟨389, 320⟩ ⟨13, 5⟩ ⟨931484753, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2475449008137717079⟩ supCol3N5S15G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S15G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S15G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S15G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip15_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip15 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip15_head supCol3N5Strip15_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S15G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S15G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
