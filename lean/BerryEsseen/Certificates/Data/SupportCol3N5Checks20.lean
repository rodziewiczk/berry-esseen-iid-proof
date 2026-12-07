module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 20)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl20_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl20_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl20_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip25_dbase :
    computeStripDBaseHi supCol3N5Strip25.rhoLo supCol3N5Strip25.rhoHi supCol3N5Strip25.R
      supCol3N5Strip25.bRhoHiHi supCol3N5Strip25.bRhoLoHi supCol3N5Strip25.sRhoLo = some ⟨false, 2533647033009174909⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip25_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip25 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S25G0_head :
    checkSupportHGroupHeader ⟨103, 80⟩ supCol3N5S25G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S25G0B0_bds :
    computeSubcellBounds ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩ ⟨false, 2533647033009174909⟩
      ⟨77669, 100000⟩ ⟨177669, 200000⟩ supCol3N5S25G0B0 =
      some (⟨⟨false, 2508578491191284959⟩, ⟨false, 2508578491191284959⟩⟩, ⟨⟨false, 2612810744833736658⟩, ⟨false, 2612810744833736658⟩⟩, ⟨⟨false, 23333731611540436⟩, ⟨false, 23333731611540436⟩⟩, ⟨⟨false, 164018172644587002⟩, ⟨false, 164018172644587002⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G0B0.c
      ⟨⟨false, 2508578491191284959⟩, ⟨false, 2508578491191284959⟩⟩ ⟨⟨false, 2612810744833736658⟩, ⟨false, 2612810744833736658⟩⟩ ⟨⟨false, 23333731611540436⟩, ⟨false, 23333731611540436⟩⟩ ⟨⟨false, 164018172644587002⟩, ⟨false, 164018172644587002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S25G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 35646548936834913⟩, ⟨false, 198729677682493771⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G0B0.c
      ⟨⟨false, 2508578491191284959⟩, ⟨false, 2508578491191284959⟩⟩ ⟨⟨false, 2612810744833736658⟩, ⟨false, 2612810744833736658⟩⟩ ⟨⟨false, 23333731611540436⟩, ⟨false, 23333731611540436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S25G0B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6463, 9216⟩, [⟨false, 8518284594821541⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G0B0.c
      ⟨⟨false, 2508578491191284959⟩, ⟨false, 2508578491191284959⟩⟩ ⟨⟨false, 2612810744833736658⟩, ⟨false, 2612810744833736658⟩⟩ ⟨⟨false, 23333731611540436⟩, ⟨false, 23333731611540436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S25G0B0.highPanels =
      [some ⟨⟨6463, 9216⟩, ⟨1023, 1024⟩, [⟨false, 20419436236115567⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨77669, 100000⟩ ⟨177669, 200000⟩ supCol3N5S25G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 35646548936834913⟩, ⟨false, 198729677682493771⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6463, 9216⟩, [⟨false, 8518284594821541⟩]⟩,
      some ⟨⟨6463, 9216⟩, ⟨1023, 1024⟩, [⟨false, 20419436236115567⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S25G0B0_ok :
    checkSupportSubcellSpec [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2533647033009174909⟩ ⟨77669, 100000⟩ ⟨177669, 200000⟩ supCol3N5S25G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S25G0B0_bds supCol3N5Sl20_a0_eq supCol3N5Sl20_endN_eq supCol3N5Sl20_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G0B0.c ⟨⟨false, 2508578491191284959⟩, ⟨false, 2508578491191284959⟩⟩ ⟨⟨false, 2612810744833736658⟩, ⟨false, 2612810744833736658⟩⟩ ⟨⟨false, 23333731611540436⟩, ⟨false, 23333731611540436⟩⟩ ⟨⟨false, 164018172644587002⟩, ⟨false, 164018172644587002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S25G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S25G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G0B0.c ⟨⟨false, 2508578491191284959⟩, ⟨false, 2508578491191284959⟩⟩ ⟨⟨false, 2612810744833736658⟩, ⟨false, 2612810744833736658⟩⟩ ⟨⟨false, 23333731611540436⟩, ⟨false, 23333731611540436⟩⟩ ⟨⟨false, 164018172644587002⟩, ⟨false, 164018172644587002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S25G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G0B0.c ⟨⟨false, 2508578491191284959⟩, ⟨false, 2508578491191284959⟩⟩ ⟨⟨false, 2612810744833736658⟩, ⟨false, 2612810744833736658⟩⟩ ⟨⟨false, 23333731611540436⟩, ⟨false, 23333731611540436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S25G0B0.highPanels)) (congrArg₂ List.append supCol3N5S25G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G0B0.c ⟨⟨false, 2508578491191284959⟩, ⟨false, 2508578491191284959⟩⟩ ⟨⟨false, 2612810744833736658⟩, ⟨false, 2612810744833736658⟩⟩ ⟨⟨false, 23333731611540436⟩, ⟨false, 23333731611540436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S25G0B0.highPanels)) (congrArg₂ List.append supCol3N5S25G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G0B0.c ⟨⟨false, 2508578491191284959⟩, ⟨false, 2508578491191284959⟩⟩ ⟨⟨false, 2612810744833736658⟩, ⟨false, 2612810744833736658⟩⟩ ⟨⟨false, 23333731611540436⟩, ⟨false, 23333731611540436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S25G0B0.highPanels))) = []))))))
    supCol3N5S25G0B0_fin

private theorem supCol3N5S25G0_ok :
    checkSupportHGroupSpec [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2533647033009174909⟩ supCol3N5S25G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S25G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S25G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S25G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S25G1_head :
    checkSupportHGroupHeader ⟨103, 80⟩ supCol3N5S25G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S25G1B0_bds :
    computeSubcellBounds ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩ ⟨false, 2533647033009174909⟩
      ⟨177669, 200000⟩ ⟨733007, 800000⟩ supCol3N5S25G1B0 =
      some (⟨⟨false, 2519843284544825199⟩, ⟨false, 2519843284544825199⟩⟩, ⟨⟨false, 2610925622880493591⟩, ⟨false, 2610925622880493591⟩⟩, ⟨⟨false, 18290742595784919⟩, ⟨false, 18290742595784919⟩⟩, ⟨⟨false, 145216357459856756⟩, ⟨false, 145216357459856756⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B0.c
      ⟨⟨false, 2519843284544825199⟩, ⟨false, 2519843284544825199⟩⟩ ⟨⟨false, 2610925622880493591⟩, ⟨false, 2610925622880493591⟩⟩ ⟨⟨false, 18290742595784919⟩, ⟨false, 18290742595784919⟩⟩ ⟨⟨false, 145216357459856756⟩, ⟨false, 145216357459856756⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S25G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 33664094350627938⟩, ⟨false, 199295696564823891⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B0.c
      ⟨⟨false, 2519843284544825199⟩, ⟨false, 2519843284544825199⟩⟩ ⟨⟨false, 2610925622880493591⟩, ⟨false, 2610925622880493591⟩⟩ ⟨⟨false, 18290742595784919⟩, ⟨false, 18290742595784919⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S25G1B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨2383, 3072⟩, [⟨false, 14150369116409598⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B0.c
      ⟨⟨false, 2519843284544825199⟩, ⟨false, 2519843284544825199⟩⟩ ⟨⟨false, 2610925622880493591⟩, ⟨false, 2610925622880493591⟩⟩ ⟨⟨false, 18290742595784919⟩, ⟨false, 18290742595784919⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S25G1B0.highPanels =
      [some ⟨⟨2383, 3072⟩, ⟨1023, 1024⟩, [⟨false, 16624187175390165⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨177669, 200000⟩ ⟨733007, 800000⟩ supCol3N5S25G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 33664094350627938⟩, ⟨false, 199295696564823891⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨2383, 3072⟩, [⟨false, 14150369116409598⟩]⟩,
      some ⟨⟨2383, 3072⟩, ⟨1023, 1024⟩, [⟨false, 16624187175390165⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S25G1B0_ok :
    checkSupportSubcellSpec [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2533647033009174909⟩ ⟨177669, 200000⟩ ⟨733007, 800000⟩ supCol3N5S25G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S25G1B0_bds supCol3N5Sl20_a0_eq supCol3N5Sl20_endN_eq supCol3N5Sl20_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B0.c ⟨⟨false, 2519843284544825199⟩, ⟨false, 2519843284544825199⟩⟩ ⟨⟨false, 2610925622880493591⟩, ⟨false, 2610925622880493591⟩⟩ ⟨⟨false, 18290742595784919⟩, ⟨false, 18290742595784919⟩⟩ ⟨⟨false, 145216357459856756⟩, ⟨false, 145216357459856756⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S25G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S25G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B0.c ⟨⟨false, 2519843284544825199⟩, ⟨false, 2519843284544825199⟩⟩ ⟨⟨false, 2610925622880493591⟩, ⟨false, 2610925622880493591⟩⟩ ⟨⟨false, 18290742595784919⟩, ⟨false, 18290742595784919⟩⟩ ⟨⟨false, 145216357459856756⟩, ⟨false, 145216357459856756⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S25G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B0.c ⟨⟨false, 2519843284544825199⟩, ⟨false, 2519843284544825199⟩⟩ ⟨⟨false, 2610925622880493591⟩, ⟨false, 2610925622880493591⟩⟩ ⟨⟨false, 18290742595784919⟩, ⟨false, 18290742595784919⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S25G1B0.highPanels)) (congrArg₂ List.append supCol3N5S25G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B0.c ⟨⟨false, 2519843284544825199⟩, ⟨false, 2519843284544825199⟩⟩ ⟨⟨false, 2610925622880493591⟩, ⟨false, 2610925622880493591⟩⟩ ⟨⟨false, 18290742595784919⟩, ⟨false, 18290742595784919⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S25G1B0.highPanels)) (congrArg₂ List.append supCol3N5S25G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B0.c ⟨⟨false, 2519843284544825199⟩, ⟨false, 2519843284544825199⟩⟩ ⟨⟨false, 2610925622880493591⟩, ⟨false, 2610925622880493591⟩⟩ ⟨⟨false, 18290742595784919⟩, ⟨false, 18290742595784919⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S25G1B0.highPanels))) = []))))))
    supCol3N5S25G1B0_fin

private theorem supCol3N5S25G1B1_bds :
    computeSubcellBounds ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩ ⟨false, 2533647033009174909⟩
      ⟨177669, 200000⟩ ⟨733007, 800000⟩ supCol3N5S25G1B1 =
      some (⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩, ⟨⟨false, 2552420761450274977⟩, ⟨false, 2552420761450274977⟩⟩, ⟨⟨false, 22262180372189086⟩, ⟨false, 22262180372189086⟩⟩, ⟨⟨false, 160207822813161211⟩, ⟨false, 160207822813161211⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B1.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2552420761450274977⟩, ⟨false, 2552420761450274977⟩⟩ ⟨⟨false, 22262180372189086⟩, ⟨false, 22262180372189086⟩⟩ ⟨⟨false, 160207822813161211⟩, ⟨false, 160207822813161211⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S25G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4169, 12800⟩, [(⟨false, 28483111463685596⟩, ⟨false, 195317618021147625⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B1_low1 :
    evalSupportLowChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B1.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2552420761450274977⟩, ⟨false, 2552420761450274977⟩⟩ ⟨⟨false, 22262180372189086⟩, ⟨false, 22262180372189086⟩⟩ ⟨⟨false, 160207822813161211⟩, ⟨false, 160207822813161211⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S25G1B1.lowPanels =
      [some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 5028710807733031⟩, ⟨false, 3285082343050962⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B1.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2552420761450274977⟩, ⟨false, 2552420761450274977⟩⟩ ⟨⟨false, 22262180372189086⟩, ⟨false, 22262180372189086⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S25G1B1.highPanels =
      [some ⟨⟨37, 100⟩, ⟨3403, 4608⟩, [⟨false, 11115023235008337⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B1.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2552420761450274977⟩, ⟨false, 2552420761450274977⟩⟩ ⟨⟨false, 22262180372189086⟩, ⟨false, 22262180372189086⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S25G1B1.highPanels =
      [some ⟨⟨3403, 4608⟩, ⟨1023, 1024⟩, [⟨false, 19998059612419038⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨177669, 200000⟩ ⟨733007, 800000⟩ supCol3N5S25G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4169, 12800⟩, [(⟨false, 28483111463685596⟩, ⟨false, 195317618021147625⟩)]⟩,
      some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 5028710807733031⟩, ⟨false, 3285082343050962⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨3403, 4608⟩, [⟨false, 11115023235008337⟩]⟩,
      some ⟨⟨3403, 4608⟩, ⟨1023, 1024⟩, [⟨false, 19998059612419038⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S25G1B1_ok :
    checkSupportSubcellSpec [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2533647033009174909⟩ ⟨177669, 200000⟩ ⟨733007, 800000⟩ supCol3N5S25G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S25G1B1_bds supCol3N5Sl20_a0_eq supCol3N5Sl20_endN_eq supCol3N5Sl20_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B1.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2552420761450274977⟩, ⟨false, 2552420761450274977⟩⟩ ⟨⟨false, 22262180372189086⟩, ⟨false, 22262180372189086⟩⟩ ⟨⟨false, 160207822813161211⟩, ⟨false, 160207822813161211⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S25G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S25G1B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B1.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2552420761450274977⟩, ⟨false, 2552420761450274977⟩⟩ ⟨⟨false, 22262180372189086⟩, ⟨false, 22262180372189086⟩⟩ ⟨⟨false, 160207822813161211⟩, ⟨false, 160207822813161211⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S25G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S25G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B1.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2552420761450274977⟩, ⟨false, 2552420761450274977⟩⟩ ⟨⟨false, 22262180372189086⟩, ⟨false, 22262180372189086⟩⟩ ⟨⟨false, 160207822813161211⟩, ⟨false, 160207822813161211⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S25G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B1.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2552420761450274977⟩, ⟨false, 2552420761450274977⟩⟩ ⟨⟨false, 22262180372189086⟩, ⟨false, 22262180372189086⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S25G1B1.highPanels)) (congrArg₂ List.append supCol3N5S25G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B1.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2552420761450274977⟩, ⟨false, 2552420761450274977⟩⟩ ⟨⟨false, 22262180372189086⟩, ⟨false, 22262180372189086⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S25G1B1.highPanels)) (congrArg₂ List.append supCol3N5S25G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B1.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2552420761450274977⟩, ⟨false, 2552420761450274977⟩⟩ ⟨⟨false, 22262180372189086⟩, ⟨false, 22262180372189086⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S25G1B1.highPanels))) = []))))))
    supCol3N5S25G1B1_fin

private theorem supCol3N5S25G1B2_bds :
    computeSubcellBounds ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩ ⟨false, 2533647033009174909⟩
      ⟨177669, 200000⟩ ⟨733007, 800000⟩ supCol3N5S25G1B2 =
      some (⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩, ⟨⟨false, 2414886441614302106⟩, ⟨false, 2414886441614302106⟩⟩, ⟨⟨false, 24714608311997202⟩, ⟨false, 24714608311997202⟩⟩, ⟨⟨false, 168801668833091519⟩, ⟨false, 168801668833091519⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B2.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2414886441614302106⟩, ⟨false, 2414886441614302106⟩⟩ ⟨⟨false, 24714608311997202⟩, ⟨false, 24714608311997202⟩⟩ ⟨⟨false, 168801668833091519⟩, ⟨false, 168801668833091519⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S25G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 20110622163738798⟩, ⟨false, 184627091079452848⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B2.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2414886441614302106⟩, ⟨false, 2414886441614302106⟩⟩ ⟨⟨false, 24714608311997202⟩, ⟨false, 24714608311997202⟩⟩ ⟨⟨false, 168801668833091519⟩, ⟨false, 168801668833091519⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S25G1B2.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 13707719392051996⟩, ⟨false, 13835955097204370⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B2.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2414886441614302106⟩, ⟨false, 2414886441614302106⟩⟩ ⟨⟨false, 24714608311997202⟩, ⟨false, 24714608311997202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S25G1B2.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6463, 9216⟩, [⟨false, 8986628283784275⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B2.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2414886441614302106⟩, ⟨false, 2414886441614302106⟩⟩ ⟨⟨false, 24714608311997202⟩, ⟨false, 24714608311997202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S25G1B2.highPanels =
      [some ⟨⟨6463, 9216⟩, ⟨1023, 1024⟩, [⟨false, 22096753752517630⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨177669, 200000⟩ ⟨733007, 800000⟩ supCol3N5S25G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 20110622163738798⟩, ⟨false, 184627091079452848⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 13707719392051996⟩, ⟨false, 13835955097204370⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6463, 9216⟩, [⟨false, 8986628283784275⟩]⟩,
      some ⟨⟨6463, 9216⟩, ⟨1023, 1024⟩, [⟨false, 22096753752517630⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S25G1B2_ok :
    checkSupportSubcellSpec [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2533647033009174909⟩ ⟨177669, 200000⟩ ⟨733007, 800000⟩ supCol3N5S25G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S25G1B2_bds supCol3N5Sl20_a0_eq supCol3N5Sl20_endN_eq supCol3N5Sl20_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B2.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2414886441614302106⟩, ⟨false, 2414886441614302106⟩⟩ ⟨⟨false, 24714608311997202⟩, ⟨false, 24714608311997202⟩⟩ ⟨⟨false, 168801668833091519⟩, ⟨false, 168801668833091519⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S25G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S25G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B2.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2414886441614302106⟩, ⟨false, 2414886441614302106⟩⟩ ⟨⟨false, 24714608311997202⟩, ⟨false, 24714608311997202⟩⟩ ⟨⟨false, 168801668833091519⟩, ⟨false, 168801668833091519⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S25G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S25G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B2.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2414886441614302106⟩, ⟨false, 2414886441614302106⟩⟩ ⟨⟨false, 24714608311997202⟩, ⟨false, 24714608311997202⟩⟩ ⟨⟨false, 168801668833091519⟩, ⟨false, 168801668833091519⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S25G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B2.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2414886441614302106⟩, ⟨false, 2414886441614302106⟩⟩ ⟨⟨false, 24714608311997202⟩, ⟨false, 24714608311997202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S25G1B2.highPanels)) (congrArg₂ List.append supCol3N5S25G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B2.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2414886441614302106⟩, ⟨false, 2414886441614302106⟩⟩ ⟨⟨false, 24714608311997202⟩, ⟨false, 24714608311997202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S25G1B2.highPanels)) (congrArg₂ List.append supCol3N5S25G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B2.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2414886441614302106⟩, ⟨false, 2414886441614302106⟩⟩ ⟨⟨false, 24714608311997202⟩, ⟨false, 24714608311997202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S25G1B2.highPanels))) = []))))))
    supCol3N5S25G1B2_fin

private theorem supCol3N5S25G1B3_bds :
    computeSubcellBounds ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩ ⟨false, 2533647033009174909⟩
      ⟨177669, 200000⟩ ⟨733007, 800000⟩ supCol3N5S25G1B3 =
      some (⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩, ⟨⟨false, 2321264745002046241⟩, ⟨false, 2321264745002046241⟩⟩, ⟨⟨false, 26561876236081823⟩, ⟨false, 26561876236081823⟩⟩, ⟨⟨false, 174996452293423106⟩, ⟨false, 174996452293423106⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B3_low0 :
    evalSupportLowChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B3.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2321264745002046241⟩, ⟨false, 2321264745002046241⟩⟩ ⟨⟨false, 26561876236081823⟩, ⟨false, 26561876236081823⟩⟩ ⟨⟨false, 174996452293423106⟩, ⟨false, 174996452293423106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S25G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 5349496817333168⟩, ⟨false, 135759283786818736⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B3_low1 :
    evalSupportLowChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B3.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2321264745002046241⟩, ⟨false, 2321264745002046241⟩⟩ ⟨⟨false, 26561876236081823⟩, ⟨false, 26561876236081823⟩⟩ ⟨⟨false, 174996452293423106⟩, ⟨false, 174996452293423106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S25G1B3.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 23126834558183287⟩, ⟨false, 58466732037974082⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B3_low2 :
    evalSupportLowChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B3.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2321264745002046241⟩, ⟨false, 2321264745002046241⟩⟩ ⟨⟨false, 26561876236081823⟩, ⟨false, 26561876236081823⟩⟩ ⟨⟨false, 174996452293423106⟩, ⟨false, 174996452293423106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S25G1B3.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4782659406331131⟩, ⟨false, 3624898916489312⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B3_high0 :
    evalSupportHighChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B3.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2321264745002046241⟩, ⟨false, 2321264745002046241⟩⟩ ⟨⟨false, 26561876236081823⟩, ⟨false, 26561876236081823⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S25G1B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨16161, 25600⟩, [⟨false, 7155265643657189⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B3_high1 :
    evalSupportHighChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B3.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2321264745002046241⟩, ⟨false, 2321264745002046241⟩⟩ ⟨⟨false, 26561876236081823⟩, ⟨false, 26561876236081823⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S25G1B3.highPanels =
      [some ⟨⟨16161, 25600⟩, ⟨14653, 16384⟩, [⟨false, 18742529162045270⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B3_high2 :
    evalSupportHighChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B3.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2321264745002046241⟩, ⟨false, 2321264745002046241⟩⟩ ⟨⟨false, 26561876236081823⟩, ⟨false, 26561876236081823⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S25G1B3.highPanels =
      [some ⟨⟨14653, 16384⟩, ⟨1023, 1024⟩, [⟨false, 5597624438268054⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G1B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨177669, 200000⟩ ⟨733007, 800000⟩ supCol3N5S25G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 5349496817333168⟩, ⟨false, 135759283786818736⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 23126834558183287⟩, ⟨false, 58466732037974082⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4782659406331131⟩, ⟨false, 3624898916489312⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨16161, 25600⟩, [⟨false, 7155265643657189⟩]⟩,
      some ⟨⟨16161, 25600⟩, ⟨14653, 16384⟩, [⟨false, 18742529162045270⟩]⟩,
      some ⟨⟨14653, 16384⟩, ⟨1023, 1024⟩, [⟨false, 5597624438268054⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S25G1B3_ok :
    checkSupportSubcellSpec [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2533647033009174909⟩ ⟨177669, 200000⟩ ⟨733007, 800000⟩ supCol3N5S25G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S25G1B3_bds supCol3N5Sl20_a0_eq supCol3N5Sl20_endN_eq supCol3N5Sl20_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B3.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2321264745002046241⟩, ⟨false, 2321264745002046241⟩⟩ ⟨⟨false, 26561876236081823⟩, ⟨false, 26561876236081823⟩⟩ ⟨⟨false, 174996452293423106⟩, ⟨false, 174996452293423106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S25G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S25G1B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B3.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2321264745002046241⟩, ⟨false, 2321264745002046241⟩⟩ ⟨⟨false, 26561876236081823⟩, ⟨false, 26561876236081823⟩⟩ ⟨⟨false, 174996452293423106⟩, ⟨false, 174996452293423106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S25G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S25G1B3_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B3.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2321264745002046241⟩, ⟨false, 2321264745002046241⟩⟩ ⟨⟨false, 26561876236081823⟩, ⟨false, 26561876236081823⟩⟩ ⟨⟨false, 174996452293423106⟩, ⟨false, 174996452293423106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S25G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S25G1B3_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B3.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2321264745002046241⟩, ⟨false, 2321264745002046241⟩⟩ ⟨⟨false, 26561876236081823⟩, ⟨false, 26561876236081823⟩⟩ ⟨⟨false, 174996452293423106⟩, ⟨false, 174996452293423106⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S25G1B3.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B3.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2321264745002046241⟩, ⟨false, 2321264745002046241⟩⟩ ⟨⟨false, 26561876236081823⟩, ⟨false, 26561876236081823⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S25G1B3.highPanels)) (congrArg₂ List.append supCol3N5S25G1B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B3.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2321264745002046241⟩, ⟨false, 2321264745002046241⟩⟩ ⟨⟨false, 26561876236081823⟩, ⟨false, 26561876236081823⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S25G1B3.highPanels)) (congrArg₂ List.append supCol3N5S25G1B3_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B3.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2321264745002046241⟩, ⟨false, 2321264745002046241⟩⟩ ⟨⟨false, 26561876236081823⟩, ⟨false, 26561876236081823⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S25G1B3.highPanels)) (congrArg₂ List.append supCol3N5S25G1B3_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G1B3.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2321264745002046241⟩, ⟨false, 2321264745002046241⟩⟩ ⟨⟨false, 26561876236081823⟩, ⟨false, 26561876236081823⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S25G1B3.highPanels))) = []))))))))
    supCol3N5S25G1B3_fin

private theorem supCol3N5S25G1_ok :
    checkSupportHGroupSpec [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2533647033009174909⟩ supCol3N5S25G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S25G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S25G1B0, supCol3N5S25G1B1, supCol3N5S25G1B2, supCol3N5S25G1B3] at hsc
  cases hsc with
  | head => exact supCol3N5S25G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S25G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S25G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S25G1B3_ok
        | tail _ hsc =>
          nomatch hsc

private theorem supCol3N5S25G2_head :
    checkSupportHGroupHeader ⟨103, 80⟩ supCol3N5S25G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S25G2B0_bds :
    computeSubcellBounds ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩ ⟨false, 2533647033009174909⟩
      ⟨733007, 800000⟩ ⟨377669, 400000⟩ supCol3N5S25G2B0 =
      some (⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩, ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩, ⟨⟨false, 26200978759189337⟩, ⟨false, 26200978759189337⟩⟩, ⟨⟨false, 173803543845390590⟩, ⟨false, 173803543845390590⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G2B0.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 26200978759189337⟩, ⟨false, 26200978759189337⟩⟩ ⟨⟨false, 173803543845390590⟩, ⟨false, 173803543845390590⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S25G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 5313534118124279⟩, ⟨false, 135759283786818736⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G2B0_low1 :
    evalSupportLowChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G2B0.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 26200978759189337⟩, ⟨false, 26200978759189337⟩⟩ ⟨⟨false, 173803543845390590⟩, ⟨false, 173803543845390590⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S25G2B0.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨17881, 51200⟩, [(⟨false, 26795266741980398⟩, ⟨false, 61395504829912829⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G2B0_low2 :
    evalSupportLowChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G2B0.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 26200978759189337⟩, ⟨false, 26200978759189337⟩⟩ ⟨⟨false, 173803543845390590⟩, ⟨false, 173803543845390590⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S25G2B0.lowPanels =
      [some ⟨⟨17881, 51200⟩, ⟨9, 25⟩, [(⟨false, 1086287992792822⟩, ⟨false, 703855397981416⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G2B0.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 26200978759189337⟩, ⟨false, 26200978759189337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S25G2B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨329, 512⟩, [⟨false, 7405639333575854⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G2B0.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 26200978759189337⟩, ⟨false, 26200978759189337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S25G2B0.highPanels =
      [some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 24137302106970082⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨733007, 800000⟩ ⟨377669, 400000⟩ supCol3N5S25G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 5313534118124279⟩, ⟨false, 135759283786818736⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨17881, 51200⟩, [(⟨false, 26795266741980398⟩, ⟨false, 61395504829912829⟩)]⟩,
      some ⟨⟨17881, 51200⟩, ⟨9, 25⟩, [(⟨false, 1086287992792822⟩, ⟨false, 703855397981416⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨329, 512⟩, [⟨false, 7405639333575854⟩]⟩,
      some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 24137302106970082⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S25G2B0_ok :
    checkSupportSubcellSpec [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2533647033009174909⟩ ⟨733007, 800000⟩ ⟨377669, 400000⟩ supCol3N5S25G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S25G2B0_bds supCol3N5Sl20_a0_eq supCol3N5Sl20_endN_eq supCol3N5Sl20_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G2B0.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 26200978759189337⟩, ⟨false, 26200978759189337⟩⟩ ⟨⟨false, 173803543845390590⟩, ⟨false, 173803543845390590⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S25G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S25G2B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G2B0.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 26200978759189337⟩, ⟨false, 26200978759189337⟩⟩ ⟨⟨false, 173803543845390590⟩, ⟨false, 173803543845390590⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S25G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S25G2B0_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G2B0.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 26200978759189337⟩, ⟨false, 26200978759189337⟩⟩ ⟨⟨false, 173803543845390590⟩, ⟨false, 173803543845390590⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S25G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S25G2B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G2B0.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 26200978759189337⟩, ⟨false, 26200978759189337⟩⟩ ⟨⟨false, 173803543845390590⟩, ⟨false, 173803543845390590⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S25G2B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G2B0.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 26200978759189337⟩, ⟨false, 26200978759189337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S25G2B0.highPanels)) (congrArg₂ List.append supCol3N5S25G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G2B0.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 26200978759189337⟩, ⟨false, 26200978759189337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S25G2B0.highPanels)) (congrArg₂ List.append supCol3N5S25G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G2B0.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 26200978759189337⟩, ⟨false, 26200978759189337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S25G2B0.highPanels))) = []))))))
    supCol3N5S25G2B0_fin

private theorem supCol3N5S25G2_ok :
    checkSupportHGroupSpec [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2533647033009174909⟩ supCol3N5S25G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S25G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S25G2B0] at hsc
  cases hsc with
  | head => exact supCol3N5S25G2B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S25G3_head :
    checkSupportHGroupHeader ⟨103, 80⟩ supCol3N5S25G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S25G3B0_bds :
    computeSubcellBounds ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩ ⟨false, 2533647033009174909⟩
      ⟨377669, 400000⟩ ⟨1, 1⟩ supCol3N5S25G3B0 =
      some (⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩, ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩, ⟨⟨false, 24537837837760434⟩, ⟨false, 24537837837760434⟩⟩, ⟨⟨false, 168196911147944630⟩, ⟨false, 168196911147944630⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G3B0_low0 :
    evalSupportLowChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G3B0.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 24537837837760434⟩, ⟨false, 24537837837760434⟩⟩ ⟨⟨false, 168196911147944630⟩, ⟨false, 168196911147944630⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S25G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 20041554058582941⟩, ⟨false, 184627091079452848⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G3B0_low1 :
    evalSupportLowChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G3B0.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 24537837837760434⟩, ⟨false, 24537837837760434⟩⟩ ⟨⟨false, 168196911147944630⟩, ⟨false, 168196911147944630⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S25G3B0.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 13713799877000596⟩, ⟨false, 13835955097204370⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G3B0_high0 :
    evalSupportHighChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G3B0.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 24537837837760434⟩, ⟨false, 24537837837760434⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S25G3B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6463, 9216⟩, [⟨false, 8967356142388876⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G3B0_high1 :
    evalSupportHighChunk16 [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G3B0.c
      ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 24537837837760434⟩, ⟨false, 24537837837760434⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S25G3B0.highPanels =
      [some ⟨⟨6463, 9216⟩, ⟨1023, 1024⟩, [⟨false, 22096753752517630⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S25G3B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨377669, 400000⟩ ⟨1, 1⟩ supCol3N5S25G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 20041554058582941⟩, ⟨false, 184627091079452848⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 13713799877000596⟩, ⟨false, 13835955097204370⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6463, 9216⟩, [⟨false, 8967356142388876⟩]⟩,
      some ⟨⟨6463, 9216⟩, ⟨1023, 1024⟩, [⟨false, 22096753752517630⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S25G3B0_ok :
    checkSupportSubcellSpec [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2533647033009174909⟩ ⟨377669, 400000⟩ ⟨1, 1⟩ supCol3N5S25G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S25G3B0_bds supCol3N5Sl20_a0_eq supCol3N5Sl20_endN_eq supCol3N5Sl20_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G3B0.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 24537837837760434⟩, ⟨false, 24537837837760434⟩⟩ ⟨⟨false, 168196911147944630⟩, ⟨false, 168196911147944630⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S25G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S25G3B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G3B0.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 24537837837760434⟩, ⟨false, 24537837837760434⟩⟩ ⟨⟨false, 168196911147944630⟩, ⟨false, 168196911147944630⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S25G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S25G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G3B0.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 24537837837760434⟩, ⟨false, 24537837837760434⟩⟩ ⟨⟨false, 168196911147944630⟩, ⟨false, 168196911147944630⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S25G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G3B0.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 24537837837760434⟩, ⟨false, 24537837837760434⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S25G3B0.highPanels)) (congrArg₂ List.append supCol3N5S25G3B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G3B0.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 24537837837760434⟩, ⟨false, 24537837837760434⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S25G3B0.highPanels)) (congrArg₂ List.append supCol3N5S25G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ supCol3N5S25G3B0.c ⟨⟨false, 2533647033009174909⟩, ⟨false, 2533647033009174909⟩⟩ ⟨⟨false, 2643848351874743734⟩, ⟨false, 2643848351874743734⟩⟩ ⟨⟨false, 24537837837760434⟩, ⟨false, 24537837837760434⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S25G3B0.highPanels))) = []))))))
    supCol3N5S25G3B0_fin

private theorem supCol3N5S25G3_ok :
    checkSupportHGroupSpec [5] ⟨203, 160⟩ ⟨103, 80⟩ ⟨117, 40⟩ ⟨910088493, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2533647033009174909⟩ supCol3N5S25G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S25G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S25G3B0] at hsc
  cases hsc with
  | head => exact supCol3N5S25G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip25_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip25 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip25_head supCol3N5Strip25_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S25G0, supCol3N5S25G1, supCol3N5S25G2, supCol3N5S25G3] at hgrp
  cases hgrp with
  | head => exact supCol3N5S25G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S25G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S25G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N5S25G3_ok
        | tail _ hgrp =>
          nomatch hgrp

private theorem supCol3N5Strip26_dbase :
    computeStripDBaseHi supCol3N5Strip26.rhoLo supCol3N5Strip26.rhoHi supCol3N5Strip26.R
      supCol3N5Strip26.bRhoHiHi supCol3N5Strip26.bRhoLoHi supCol3N5Strip26.sRhoLo = some ⟨false, 2548960596449043389⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip26_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip26 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S26G0_head :
    checkSupportHGroupHeader ⟨209, 160⟩ supCol3N5S26G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S26G0B0_bds :
    computeSubcellBounds ⟨103, 80⟩ ⟨209, 160⟩ ⟨117, 40⟩ ⟨226155223, 250000000⟩ ⟨false, 2548960596449043389⟩
      ⟨15311, 20000⟩ ⟨1, 1⟩ supCol3N5S26G0B0 =
      some (⟨⟨false, 2548960596449043389⟩, ⟨false, 2548960596449043389⟩⟩, ⟨⟨false, 2741082711479171784⟩, ⟨false, 2741082711479171784⟩⟩, ⟨⟨false, 28437132505998068⟩, ⟨false, 28437132505998068⟩⟩, ⟨⟨false, 181068444505163764⟩, ⟨false, 181068444505163764⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S26G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨103, 80⟩ ⟨209, 160⟩ ⟨117, 40⟩ supCol3N5S26G0B0.c
      ⟨⟨false, 2548960596449043389⟩, ⟨false, 2548960596449043389⟩⟩ ⟨⟨false, 2741082711479171784⟩, ⟨false, 2741082711479171784⟩⟩ ⟨⟨false, 28437132505998068⟩, ⟨false, 28437132505998068⟩⟩ ⟨⟨false, 181068444505163764⟩, ⟨false, 181068444505163764⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S26G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 20415290567512257⟩, ⟨false, 182962675363320994⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S26G0B0_low1 :
    evalSupportLowChunk16 [5] ⟨103, 80⟩ ⟨209, 160⟩ ⟨117, 40⟩ supCol3N5S26G0B0.c
      ⟨⟨false, 2548960596449043389⟩, ⟨false, 2548960596449043389⟩⟩ ⟨⟨false, 2741082711479171784⟩, ⟨false, 2741082711479171784⟩⟩ ⟨⟨false, 28437132505998068⟩, ⟨false, 28437132505998068⟩⟩ ⟨⟨false, 181068444505163764⟩, ⟨false, 181068444505163764⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S26G0B0.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 14516714910851281⟩, ⟨false, 14936961373218862⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S26G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨103, 80⟩ ⟨209, 160⟩ ⟨117, 40⟩ supCol3N5S26G0B0.c
      ⟨⟨false, 2548960596449043389⟩, ⟨false, 2548960596449043389⟩⟩ ⟨⟨false, 2741082711479171784⟩, ⟨false, 2741082711479171784⟩⟩ ⟨⟨false, 28437132505998068⟩, ⟨false, 28437132505998068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S26G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨339, 512⟩, [⟨false, 8873821467830567⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S26G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨103, 80⟩ ⟨209, 160⟩ ⟨117, 40⟩ supCol3N5S26G0B0.c
      ⟨⟨false, 2548960596449043389⟩, ⟨false, 2548960596449043389⟩⟩ ⟨⟨false, 2741082711479171784⟩, ⟨false, 2741082711479171784⟩⟩ ⟨⟨false, 28437132505998068⟩, ⟨false, 28437132505998068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S26G0B0.highPanels =
      [some ⟨⟨339, 512⟩, ⟨1023, 1024⟩, [⟨false, 24854879883094393⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S26G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨103, 80⟩ ⟨209, 160⟩ ⟨117, 40⟩ ⟨226155223, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨15311, 20000⟩ ⟨1, 1⟩ supCol3N5S26G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 20415290567512257⟩, ⟨false, 182962675363320994⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 14516714910851281⟩, ⟨false, 14936961373218862⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨339, 512⟩, [⟨false, 8873821467830567⟩]⟩,
      some ⟨⟨339, 512⟩, ⟨1023, 1024⟩, [⟨false, 24854879883094393⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S26G0B0_ok :
    checkSupportSubcellSpec [5] ⟨103, 80⟩ ⟨209, 160⟩ ⟨117, 40⟩ ⟨226155223, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2548960596449043389⟩ ⟨15311, 20000⟩ ⟨1, 1⟩ supCol3N5S26G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S26G0B0_bds supCol3N5Sl20_a0_eq supCol3N5Sl20_endN_eq supCol3N5Sl20_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨103, 80⟩ ⟨209, 160⟩ ⟨117, 40⟩ supCol3N5S26G0B0.c ⟨⟨false, 2548960596449043389⟩, ⟨false, 2548960596449043389⟩⟩ ⟨⟨false, 2741082711479171784⟩, ⟨false, 2741082711479171784⟩⟩ ⟨⟨false, 28437132505998068⟩, ⟨false, 28437132505998068⟩⟩ ⟨⟨false, 181068444505163764⟩, ⟨false, 181068444505163764⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S26G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S26G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨103, 80⟩ ⟨209, 160⟩ ⟨117, 40⟩ supCol3N5S26G0B0.c ⟨⟨false, 2548960596449043389⟩, ⟨false, 2548960596449043389⟩⟩ ⟨⟨false, 2741082711479171784⟩, ⟨false, 2741082711479171784⟩⟩ ⟨⟨false, 28437132505998068⟩, ⟨false, 28437132505998068⟩⟩ ⟨⟨false, 181068444505163764⟩, ⟨false, 181068444505163764⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S26G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S26G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨103, 80⟩ ⟨209, 160⟩ ⟨117, 40⟩ supCol3N5S26G0B0.c ⟨⟨false, 2548960596449043389⟩, ⟨false, 2548960596449043389⟩⟩ ⟨⟨false, 2741082711479171784⟩, ⟨false, 2741082711479171784⟩⟩ ⟨⟨false, 28437132505998068⟩, ⟨false, 28437132505998068⟩⟩ ⟨⟨false, 181068444505163764⟩, ⟨false, 181068444505163764⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S26G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨103, 80⟩ ⟨209, 160⟩ ⟨117, 40⟩ supCol3N5S26G0B0.c ⟨⟨false, 2548960596449043389⟩, ⟨false, 2548960596449043389⟩⟩ ⟨⟨false, 2741082711479171784⟩, ⟨false, 2741082711479171784⟩⟩ ⟨⟨false, 28437132505998068⟩, ⟨false, 28437132505998068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S26G0B0.highPanels)) (congrArg₂ List.append supCol3N5S26G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨103, 80⟩ ⟨209, 160⟩ ⟨117, 40⟩ supCol3N5S26G0B0.c ⟨⟨false, 2548960596449043389⟩, ⟨false, 2548960596449043389⟩⟩ ⟨⟨false, 2741082711479171784⟩, ⟨false, 2741082711479171784⟩⟩ ⟨⟨false, 28437132505998068⟩, ⟨false, 28437132505998068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S26G0B0.highPanels)) (congrArg₂ List.append supCol3N5S26G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨103, 80⟩ ⟨209, 160⟩ ⟨117, 40⟩ supCol3N5S26G0B0.c ⟨⟨false, 2548960596449043389⟩, ⟨false, 2548960596449043389⟩⟩ ⟨⟨false, 2741082711479171784⟩, ⟨false, 2741082711479171784⟩⟩ ⟨⟨false, 28437132505998068⟩, ⟨false, 28437132505998068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S26G0B0.highPanels))) = []))))))
    supCol3N5S26G0B0_fin

private theorem supCol3N5S26G0_ok :
    checkSupportHGroupSpec [5] ⟨103, 80⟩ ⟨209, 160⟩ ⟨117, 40⟩ ⟨226155223, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2548960596449043389⟩ supCol3N5S26G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S26G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S26G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S26G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip26_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip26 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip26_head supCol3N5Strip26_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S26G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S26G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
