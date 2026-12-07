module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Data

/-!
# Bounded-Support Prawitz Cover `6 ≤ n ≤ 7` on `[237/200, 7361/4000]` — Kernel Verification (Slice 03)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N6To7Sl03_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl03_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl03_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip03_dbase :
    computeStripDBaseHi supCol3N6To7Strip03.rhoLo supCol3N6To7Strip03.rhoHi supCol3N6To7Strip03.R
      supCol3N6To7Strip03.bRhoHiHi supCol3N6To7Strip03.bRhoLoHi supCol3N6To7Strip03.sRhoLo = some ⟨false, 2456896948143326205⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip03_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip03 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G0_head :
    checkSupportHGroupHeader ⟨477, 400⟩ supCol3N6To7S03G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G0B0_bds :
    computeSubcellBounds ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨83857, 100000⟩ ⟨183857, 200000⟩ supCol3N6To7S03G0B0 =
      some (⟨⟨false, 2434722339606170342⟩, ⟨false, 2434722339606170342⟩⟩, ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩, ⟨⟨false, 14589678440594596⟩, ⟨false, 14589678440594596⟩⟩, ⟨⟨false, 129694849625805876⟩, ⟨false, 129694849625805876⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G0B0.c
      ⟨⟨false, 2434722339606170342⟩, ⟨false, 2434722339606170342⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 14589678440594596⟩, ⟨false, 14589678440594596⟩⟩ ⟨⟨false, 129694849625805876⟩, ⟨false, 129694849625805876⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1657, 6400⟩, [(⟨false, 17748087080025859⟩, ⟨false, 169629805004216195⟩), (⟨false, 17989118090718013⟩, ⟨false, 160684466172514085⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G0B0.c
      ⟨⟨false, 2434722339606170342⟩, ⟨false, 2434722339606170342⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 14589678440594596⟩, ⟨false, 14589678440594596⟩⟩ ⟨⟨false, 129694849625805876⟩, ⟨false, 129694849625805876⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G0B0.lowPanels =
      [some ⟨⟨1657, 6400⟩, ⟨17, 50⟩, [(⟨false, 7276807210337518⟩, ⟨false, 7123560556191851⟩), (⟨false, 5819719595407877⟩, ⟨false, 4953946265926380⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G0B0.c
      ⟨⟨false, 2434722339606170342⟩, ⟨false, 2434722339606170342⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 14589678440594596⟩, ⟨false, 14589678440594596⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G0B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨367, 512⟩, [⟨false, 6013490352651408⟩, ⟨false, 3568439049610358⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G0B0.c
      ⟨⟨false, 2434722339606170342⟩, ⟨false, 2434722339606170342⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 14589678440594596⟩, ⟨false, 14589678440594596⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G0B0.highPanels =
      [some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 17828483280687453⟩, ⟨false, 15787355110973484⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨83857, 100000⟩ ⟨183857, 200000⟩ supCol3N6To7S03G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1657, 6400⟩, [(⟨false, 17748087080025859⟩, ⟨false, 169629805004216195⟩), (⟨false, 17989118090718013⟩, ⟨false, 160684466172514085⟩)]⟩,
      some ⟨⟨1657, 6400⟩, ⟨17, 50⟩, [(⟨false, 7276807210337518⟩, ⟨false, 7123560556191851⟩), (⟨false, 5819719595407877⟩, ⟨false, 4953946265926380⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨367, 512⟩, [⟨false, 6013490352651408⟩, ⟨false, 3568439049610358⟩]⟩,
      some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 17828483280687453⟩, ⟨false, 15787355110973484⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨83857, 100000⟩ ⟨183857, 200000⟩ supCol3N6To7S03G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S03G0B0_bds supCol3N6To7Sl03_a0_eq supCol3N6To7Sl03_endN_eq supCol3N6To7Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G0B0.c ⟨⟨false, 2434722339606170342⟩, ⟨false, 2434722339606170342⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 14589678440594596⟩, ⟨false, 14589678440594596⟩⟩ ⟨⟨false, 129694849625805876⟩, ⟨false, 129694849625805876⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G0B0.c ⟨⟨false, 2434722339606170342⟩, ⟨false, 2434722339606170342⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 14589678440594596⟩, ⟨false, 14589678440594596⟩⟩ ⟨⟨false, 129694849625805876⟩, ⟨false, 129694849625805876⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G0B0.c ⟨⟨false, 2434722339606170342⟩, ⟨false, 2434722339606170342⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 14589678440594596⟩, ⟨false, 14589678440594596⟩⟩ ⟨⟨false, 129694849625805876⟩, ⟨false, 129694849625805876⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G0B0.c ⟨⟨false, 2434722339606170342⟩, ⟨false, 2434722339606170342⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 14589678440594596⟩, ⟨false, 14589678440594596⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S03G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G0B0.c ⟨⟨false, 2434722339606170342⟩, ⟨false, 2434722339606170342⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 14589678440594596⟩, ⟨false, 14589678440594596⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S03G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G0B0.c ⟨⟨false, 2434722339606170342⟩, ⟨false, 2434722339606170342⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 14589678440594596⟩, ⟨false, 14589678440594596⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G0B0.highPanels))) = []))))))
    supCol3N6To7S03G0B0_fin

private theorem supCol3N6To7S03G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ supCol3N6To7S03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S03G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S03G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S03G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N6To7S03G1_head :
    checkSupportHGroupHeader ⟨477, 400⟩ supCol3N6To7S03G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G1B0_bds :
    computeSubcellBounds ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B0 =
      some (⟨⟨false, 2439411907653347762⟩, ⟨false, 2439411907653347762⟩⟩, ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩, ⟨⟨false, 11406341819218486⟩, ⟨false, 11406341819218486⟩⟩, ⟨⟨false, 114676138635172824⟩, ⟨false, 114676138635172824⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B0.c
      ⟨⟨false, 2439411907653347762⟩, ⟨false, 2439411907653347762⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 11406341819218486⟩, ⟨false, 11406341819218486⟩⟩ ⟨⟨false, 114676138635172824⟩, ⟨false, 114676138635172824⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 23996522759125293⟩, ⟨false, 176996219378078909⟩), (⟨false, 23130485819280462⟩, ⟨false, 165932817840421544⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B0.c
      ⟨⟨false, 2439411907653347762⟩, ⟨false, 2439411907653347762⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 11406341819218486⟩, ⟨false, 11406341819218486⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G1B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨1429, 1792⟩, [⟨false, 9100582784819721⟩, ⟨false, 6056759236084928⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B0.c
      ⟨⟨false, 2439411907653347762⟩, ⟨false, 2439411907653347762⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 11406341819218486⟩, ⟨false, 11406341819218486⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G1B0.highPanels =
      [some ⟨⟨1429, 1792⟩, ⟨1023, 1024⟩, [⟨false, 13973972818215423⟩, ⟨false, 12923638233829141⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 23996522759125293⟩, ⟨false, 176996219378078909⟩), (⟨false, 23130485819280462⟩, ⟨false, 165932817840421544⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨1429, 1792⟩, [⟨false, 9100582784819721⟩, ⟨false, 6056759236084928⟩]⟩,
      some ⟨⟨1429, 1792⟩, ⟨1023, 1024⟩, [⟨false, 13973972818215423⟩, ⟨false, 12923638233829141⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G1B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S03G1B0_bds supCol3N6To7Sl03_a0_eq supCol3N6To7Sl03_endN_eq supCol3N6To7Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B0.c ⟨⟨false, 2439411907653347762⟩, ⟨false, 2439411907653347762⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 11406341819218486⟩, ⟨false, 11406341819218486⟩⟩ ⟨⟨false, 114676138635172824⟩, ⟨false, 114676138635172824⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G1B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B0.c ⟨⟨false, 2439411907653347762⟩, ⟨false, 2439411907653347762⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 11406341819218486⟩, ⟨false, 11406341819218486⟩⟩ ⟨⟨false, 114676138635172824⟩, ⟨false, 114676138635172824⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S03G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B0.c ⟨⟨false, 2439411907653347762⟩, ⟨false, 2439411907653347762⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 11406341819218486⟩, ⟨false, 11406341819218486⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G1B0.highPanels)) (congrArg₂ List.append supCol3N6To7S03G1B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B0.c ⟨⟨false, 2439411907653347762⟩, ⟨false, 2439411907653347762⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 11406341819218486⟩, ⟨false, 11406341819218486⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G1B0.highPanels)) (congrArg₂ List.append supCol3N6To7S03G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B0.c ⟨⟨false, 2439411907653347762⟩, ⟨false, 2439411907653347762⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 11406341819218486⟩, ⟨false, 11406341819218486⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G1B0.highPanels))) = []))))))
    supCol3N6To7S03G1B0_fin

private theorem supCol3N6To7S03G1B1_bds :
    computeSubcellBounds ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B1 =
      some (⟨⟨false, 2455725702618215968⟩, ⟨false, 2455725702618215968⟩⟩, ⟨⟨false, 2035873502732230737⟩, ⟨false, 2035873502732230737⟩⟩, ⟨⟨false, 14001491822480833⟩, ⟨false, 14001491822480833⟩⟩, ⟨⟨false, 127053614740845001⟩, ⟨false, 127053614740845001⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B1_low0 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B1.c
      ⟨⟨false, 2455725702618215968⟩, ⟨false, 2455725702618215968⟩⟩ ⟨⟨false, 2035873502732230737⟩, ⟨false, 2035873502732230737⟩⟩ ⟨⟨false, 14001491822480833⟩, ⟨false, 14001491822480833⟩⟩ ⟨⟨false, 127053614740845001⟩, ⟨false, 127053614740845001⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6109, 25600⟩, [(⟨false, 14837396649065158⟩, ⟨false, 166862362076500385⟩), (⟨false, 15302538348532036⟩, ⟨false, 158801499575818284⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B1_low1 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B1.c
      ⟨⟨false, 2455725702618215968⟩, ⟨false, 2455725702618215968⟩⟩ ⟨⟨false, 2035873502732230737⟩, ⟨false, 2035873502732230737⟩⟩ ⟨⟨false, 14001491822480833⟩, ⟨false, 14001491822480833⟩⟩ ⟨⟨false, 127053614740845001⟩, ⟨false, 127053614740845001⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G1B1.lowPanels =
      [some ⟨⟨6109, 25600⟩, ⟨17, 50⟩, [(⟨false, 9051040984785720⟩, ⟨false, 11085342657860428⟩), (⟨false, 7412340525003032⟩, ⟨false, 7996131052512974⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B1_high0 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B1.c
      ⟨⟨false, 2455725702618215968⟩, ⟨false, 2455725702618215968⟩⟩ ⟨⟨false, 2035873502732230737⟩, ⟨false, 2035873502732230737⟩⟩ ⟨⟨false, 14001491822480833⟩, ⟨false, 14001491822480833⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G1B1.highPanels =
      [some ⟨⟨17, 50⟩, ⟨185, 256⟩, [⟨false, 5314208212439694⟩, ⟨false, 3110857372491195⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B1_high1 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B1.c
      ⟨⟨false, 2455725702618215968⟩, ⟨false, 2455725702618215968⟩⟩ ⟨⟨false, 2035873502732230737⟩, ⟨false, 2035873502732230737⟩⟩ ⟨⟨false, 14001491822480833⟩, ⟨false, 14001491822480833⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G1B1.highPanels =
      [some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 17925474872120321⟩, ⟨false, 15926502662354407⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B1_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6109, 25600⟩, [(⟨false, 14837396649065158⟩, ⟨false, 166862362076500385⟩), (⟨false, 15302538348532036⟩, ⟨false, 158801499575818284⟩)]⟩,
      some ⟨⟨6109, 25600⟩, ⟨17, 50⟩, [(⟨false, 9051040984785720⟩, ⟨false, 11085342657860428⟩), (⟨false, 7412340525003032⟩, ⟨false, 7996131052512974⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨185, 256⟩, [⟨false, 5314208212439694⟩, ⟨false, 3110857372491195⟩]⟩,
      some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 17925474872120321⟩, ⟨false, 15926502662354407⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G1B1_ok :
    checkSupportSubcellSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S03G1B1_bds supCol3N6To7Sl03_a0_eq supCol3N6To7Sl03_endN_eq supCol3N6To7Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B1.c ⟨⟨false, 2455725702618215968⟩, ⟨false, 2455725702618215968⟩⟩ ⟨⟨false, 2035873502732230737⟩, ⟨false, 2035873502732230737⟩⟩ ⟨⟨false, 14001491822480833⟩, ⟨false, 14001491822480833⟩⟩ ⟨⟨false, 127053614740845001⟩, ⟨false, 127053614740845001⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G1B1.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G1B1_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B1.c ⟨⟨false, 2455725702618215968⟩, ⟨false, 2455725702618215968⟩⟩ ⟨⟨false, 2035873502732230737⟩, ⟨false, 2035873502732230737⟩⟩ ⟨⟨false, 14001491822480833⟩, ⟨false, 14001491822480833⟩⟩ ⟨⟨false, 127053614740845001⟩, ⟨false, 127053614740845001⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G1B1.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B1.c ⟨⟨false, 2455725702618215968⟩, ⟨false, 2455725702618215968⟩⟩ ⟨⟨false, 2035873502732230737⟩, ⟨false, 2035873502732230737⟩⟩ ⟨⟨false, 14001491822480833⟩, ⟨false, 14001491822480833⟩⟩ ⟨⟨false, 127053614740845001⟩, ⟨false, 127053614740845001⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B1.c ⟨⟨false, 2455725702618215968⟩, ⟨false, 2455725702618215968⟩⟩ ⟨⟨false, 2035873502732230737⟩, ⟨false, 2035873502732230737⟩⟩ ⟨⟨false, 14001491822480833⟩, ⟨false, 14001491822480833⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G1B1.highPanels)) (congrArg₂ List.append supCol3N6To7S03G1B1_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B1.c ⟨⟨false, 2455725702618215968⟩, ⟨false, 2455725702618215968⟩⟩ ⟨⟨false, 2035873502732230737⟩, ⟨false, 2035873502732230737⟩⟩ ⟨⟨false, 14001491822480833⟩, ⟨false, 14001491822480833⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G1B1.highPanels)) (congrArg₂ List.append supCol3N6To7S03G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B1.c ⟨⟨false, 2455725702618215968⟩, ⟨false, 2455725702618215968⟩⟩ ⟨⟨false, 2035873502732230737⟩, ⟨false, 2035873502732230737⟩⟩ ⟨⟨false, 14001491822480833⟩, ⟨false, 14001491822480833⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G1B1.highPanels))) = []))))))
    supCol3N6To7S03G1B1_fin

private theorem supCol3N6To7S03G1B2_bds :
    computeSubcellBounds ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B2 =
      some (⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩, ⟨⟨false, 1954714520018019706⟩, ⟨false, 1954714520018019706⟩⟩, ⟨⟨false, 15633328087943551⟩, ⟨false, 15633328087943551⟩⟩, ⟨⟨false, 134253492100445421⟩, ⟨false, 134253492100445421⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B2_low0 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B2.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1954714520018019706⟩, ⟨false, 1954714520018019706⟩⟩ ⟨⟨false, 15633328087943551⟩, ⟨false, 15633328087943551⟩⟩ ⟨⟨false, 134253492100445421⟩, ⟨false, 134253492100445421⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6109, 25600⟩, [(⟨false, 15615102011893320⟩, ⟨false, 166862362076500385⟩), (⟨false, 16106527466862601⟩, ⟨false, 158801499575818284⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B2_low1 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B2.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1954714520018019706⟩, ⟨false, 1954714520018019706⟩⟩ ⟨⟨false, 15633328087943551⟩, ⟨false, 15633328087943551⟩⟩ ⟨⟨false, 134253492100445421⟩, ⟨false, 134253492100445421⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G1B2.lowPanels =
      [some ⟨⟨6109, 25600⟩, ⟨17, 50⟩, [(⟨false, 9174416609886164⟩, ⟨false, 11058277179423157⟩), (⟨false, 7474998831738446⟩, ⟨false, 7969129341745082⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B2_high0 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B2.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1954714520018019706⟩, ⟨false, 1954714520018019706⟩⟩ ⟨⟨false, 15633328087943551⟩, ⟨false, 15633328087943551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G1B2.highPanels =
      [some ⟨⟨17, 50⟩, ⟨329, 512⟩, [⟨false, 2959894746756171⟩, ⟨false, 1526156310247191⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B2_high1 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B2.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1954714520018019706⟩, ⟨false, 1954714520018019706⟩⟩ ⟨⟨false, 15633328087943551⟩, ⟨false, 15633328087943551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G1B2.highPanels =
      [some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 19640096201223095⟩, ⟨false, 17030399781788412⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B2_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6109, 25600⟩, [(⟨false, 15615102011893320⟩, ⟨false, 166862362076500385⟩), (⟨false, 16106527466862601⟩, ⟨false, 158801499575818284⟩)]⟩,
      some ⟨⟨6109, 25600⟩, ⟨17, 50⟩, [(⟨false, 9174416609886164⟩, ⟨false, 11058277179423157⟩), (⟨false, 7474998831738446⟩, ⟨false, 7969129341745082⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨329, 512⟩, [⟨false, 2959894746756171⟩, ⟨false, 1526156310247191⟩]⟩,
      some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 19640096201223095⟩, ⟨false, 17030399781788412⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G1B2_ok :
    checkSupportSubcellSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S03G1B2_bds supCol3N6To7Sl03_a0_eq supCol3N6To7Sl03_endN_eq supCol3N6To7Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B2.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1954714520018019706⟩, ⟨false, 1954714520018019706⟩⟩ ⟨⟨false, 15633328087943551⟩, ⟨false, 15633328087943551⟩⟩ ⟨⟨false, 134253492100445421⟩, ⟨false, 134253492100445421⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G1B2.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G1B2_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B2.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1954714520018019706⟩, ⟨false, 1954714520018019706⟩⟩ ⟨⟨false, 15633328087943551⟩, ⟨false, 15633328087943551⟩⟩ ⟨⟨false, 134253492100445421⟩, ⟨false, 134253492100445421⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G1B2.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B2.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1954714520018019706⟩, ⟨false, 1954714520018019706⟩⟩ ⟨⟨false, 15633328087943551⟩, ⟨false, 15633328087943551⟩⟩ ⟨⟨false, 134253492100445421⟩, ⟨false, 134253492100445421⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B2.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1954714520018019706⟩, ⟨false, 1954714520018019706⟩⟩ ⟨⟨false, 15633328087943551⟩, ⟨false, 15633328087943551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G1B2.highPanels)) (congrArg₂ List.append supCol3N6To7S03G1B2_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B2.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1954714520018019706⟩, ⟨false, 1954714520018019706⟩⟩ ⟨⟨false, 15633328087943551⟩, ⟨false, 15633328087943551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G1B2.highPanels)) (congrArg₂ List.append supCol3N6To7S03G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B2.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1954714520018019706⟩, ⟨false, 1954714520018019706⟩⟩ ⟨⟨false, 15633328087943551⟩, ⟨false, 15633328087943551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G1B2.highPanels))) = []))))))
    supCol3N6To7S03G1B2_fin

private theorem supCol3N6To7S03G1B3_bds :
    computeSubcellBounds ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B3 =
      some (⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩, ⟨⟨false, 1879374618452372247⟩, ⟨false, 1879374618452372247⟩⟩, ⟨⟨false, 16524564659808657⟩, ⟨false, 16524564659808657⟩⟩, ⟨⟨false, 138027265243355914⟩, ⟨false, 138027265243355914⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B3_low0 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B3.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1879374618452372247⟩, ⟨false, 1879374618452372247⟩⟩ ⟨⟨false, 16524564659808657⟩, ⟨false, 16524564659808657⟩⟩ ⟨⟨false, 138027265243355914⟩, ⟨false, 138027265243355914⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5071, 25600⟩, [(⟨false, 11109445372985108⟩, ⟨false, 155721217585226470⟩), (⟨false, 11848520724533158⟩, ⟨false, 149683095685617543⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B3_low1 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B3.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1879374618452372247⟩, ⟨false, 1879374618452372247⟩⟩ ⟨⟨false, 16524564659808657⟩, ⟨false, 16524564659808657⟩⟩ ⟨⟨false, 138027265243355914⟩, ⟨false, 138027265243355914⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G1B3.lowPanels =
      [some ⟨⟨5071, 25600⟩, ⟨17, 50⟩, [(⟨false, 14123087093496911⟩, ⟨false, 22174091698626138⟩), (⟨false, 12105438225831705⟩, ⟨false, 17059455097422344⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B3_high0 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B3.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1879374618452372247⟩, ⟨false, 1879374618452372247⟩⟩ ⟨⟨false, 16524564659808657⟩, ⟨false, 16524564659808657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G1B3.highPanels =
      [some ⟨⟨17, 50⟩, ⟨61, 100⟩, [⟨false, 2515806662893686⟩, ⟨false, 1277412007065118⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B3_high1 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B3.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1879374618452372247⟩, ⟨false, 1879374618452372247⟩⟩ ⟨⟨false, 16524564659808657⟩, ⟨false, 16524564659808657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G1B3.highPanels =
      [some ⟨⟨61, 100⟩, ⟨1023, 1024⟩, [⟨false, 19867366040769491⟩, ⟨false, 17144136124885597⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B3_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5071, 25600⟩, [(⟨false, 11109445372985108⟩, ⟨false, 155721217585226470⟩), (⟨false, 11848520724533158⟩, ⟨false, 149683095685617543⟩)]⟩,
      some ⟨⟨5071, 25600⟩, ⟨17, 50⟩, [(⟨false, 14123087093496911⟩, ⟨false, 22174091698626138⟩), (⟨false, 12105438225831705⟩, ⟨false, 17059455097422344⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨61, 100⟩, [⟨false, 2515806662893686⟩, ⟨false, 1277412007065118⟩]⟩,
      some ⟨⟨61, 100⟩, ⟨1023, 1024⟩, [⟨false, 19867366040769491⟩, ⟨false, 17144136124885597⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G1B3_ok :
    checkSupportSubcellSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S03G1B3_bds supCol3N6To7Sl03_a0_eq supCol3N6To7Sl03_endN_eq supCol3N6To7Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B3.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1879374618452372247⟩, ⟨false, 1879374618452372247⟩⟩ ⟨⟨false, 16524564659808657⟩, ⟨false, 16524564659808657⟩⟩ ⟨⟨false, 138027265243355914⟩, ⟨false, 138027265243355914⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G1B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G1B3_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B3.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1879374618452372247⟩, ⟨false, 1879374618452372247⟩⟩ ⟨⟨false, 16524564659808657⟩, ⟨false, 16524564659808657⟩⟩ ⟨⟨false, 138027265243355914⟩, ⟨false, 138027265243355914⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G1B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B3.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1879374618452372247⟩, ⟨false, 1879374618452372247⟩⟩ ⟨⟨false, 16524564659808657⟩, ⟨false, 16524564659808657⟩⟩ ⟨⟨false, 138027265243355914⟩, ⟨false, 138027265243355914⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B3.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1879374618452372247⟩, ⟨false, 1879374618452372247⟩⟩ ⟨⟨false, 16524564659808657⟩, ⟨false, 16524564659808657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G1B3.highPanels)) (congrArg₂ List.append supCol3N6To7S03G1B3_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B3.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1879374618452372247⟩, ⟨false, 1879374618452372247⟩⟩ ⟨⟨false, 16524564659808657⟩, ⟨false, 16524564659808657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G1B3.highPanels)) (congrArg₂ List.append supCol3N6To7S03G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B3.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1879374618452372247⟩, ⟨false, 1879374618452372247⟩⟩ ⟨⟨false, 16524564659808657⟩, ⟨false, 16524564659808657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G1B3.highPanels))) = []))))))
    supCol3N6To7S03G1B3_fin

private theorem supCol3N6To7S03G1B4_bds :
    computeSubcellBounds ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B4 =
      some (⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩, ⟨⟨false, 1832020032617387187⟩, ⟨false, 1832020032617387187⟩⟩, ⟨⟨false, 16987823911288514⟩, ⟨false, 16987823911288514⟩⟩, ⟨⟨false, 139948660242958117⟩, ⟨false, 139948660242958117⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B4_low0 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B4.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1832020032617387187⟩, ⟨false, 1832020032617387187⟩⟩ ⟨⟨false, 16987823911288514⟩, ⟨false, 16987823911288514⟩⟩ ⟨⟨false, 139948660242958117⟩, ⟨false, 139948660242958117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1757, 12800⟩, [(⟨false, 4694265013776751⟩, ⟨false, 126708732104097258⟩), (⟨false, 5230394812881585⟩, ⟨false, 123869914599341653⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B4_low1 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B4.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1832020032617387187⟩, ⟨false, 1832020032617387187⟩⟩ ⟨⟨false, 16987823911288514⟩, ⟨false, 16987823911288514⟩⟩ ⟨⟨false, 139948660242958117⟩, ⟨false, 139948660242958117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G1B4.lowPanels =
      [some ⟨⟨1757, 12800⟩, ⟨3833, 12800⟩, [(⟨false, 17617827506672484⟩, ⟨false, 48666585466696639⟩), (⟨false, 16554108912422390⟩, ⟨false, 41220820954845231⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B4_low2 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B4.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1832020032617387187⟩, ⟨false, 1832020032617387187⟩⟩ ⟨⟨false, 16987823911288514⟩, ⟨false, 16987823911288514⟩⟩ ⟨⟨false, 139948660242958117⟩, ⟨false, 139948660242958117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S03G1B4.lowPanels =
      [some ⟨⟨3833, 12800⟩, ⟨17, 50⟩, [(⟨false, 3079631765292602⟩, ⟨false, 2495391013626408⟩), (⟨false, 2272673716174135⟩, ⟨false, 1622292495764671⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B4_high0 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B4.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1832020032617387187⟩, ⟨false, 1832020032617387187⟩⟩ ⟨⟨false, 16987823911288514⟩, ⟨false, 16987823911288514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G1B4.highPanels =
      [some ⟨⟨17, 50⟩, ⟨29, 50⟩, [⟨false, 2317195939005794⟩, ⟨false, 1171504068442944⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B4_high1 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B4.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1832020032617387187⟩, ⟨false, 1832020032617387187⟩⟩ ⟨⟨false, 16987823911288514⟩, ⟨false, 16987823911288514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G1B4.highPanels =
      [some ⟨⟨29, 50⟩, ⟨6029, 7168⟩, [⟨false, 9608926442615733⟩, ⟨false, 7352094407221836⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B4_high2 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B4.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1832020032617387187⟩, ⟨false, 1832020032617387187⟩⟩ ⟨⟨false, 16987823911288514⟩, ⟨false, 16987823911288514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S03G1B4.highPanels =
      [some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 10323882260042607⟩, ⟨false, 9778798363003003⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B4_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1757, 12800⟩, [(⟨false, 4694265013776751⟩, ⟨false, 126708732104097258⟩), (⟨false, 5230394812881585⟩, ⟨false, 123869914599341653⟩)]⟩,
      some ⟨⟨1757, 12800⟩, ⟨3833, 12800⟩, [(⟨false, 17617827506672484⟩, ⟨false, 48666585466696639⟩), (⟨false, 16554108912422390⟩, ⟨false, 41220820954845231⟩)]⟩,
      some ⟨⟨3833, 12800⟩, ⟨17, 50⟩, [(⟨false, 3079631765292602⟩, ⟨false, 2495391013626408⟩), (⟨false, 2272673716174135⟩, ⟨false, 1622292495764671⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨29, 50⟩, [⟨false, 2317195939005794⟩, ⟨false, 1171504068442944⟩]⟩,
      some ⟨⟨29, 50⟩, ⟨6029, 7168⟩, [⟨false, 9608926442615733⟩, ⟨false, 7352094407221836⟩]⟩,
      some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 10323882260042607⟩, ⟨false, 9778798363003003⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G1B4_ok :
    checkSupportSubcellSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S03G1B4_bds supCol3N6To7Sl03_a0_eq supCol3N6To7Sl03_endN_eq supCol3N6To7Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1832020032617387187⟩, ⟨false, 1832020032617387187⟩⟩ ⟨⟨false, 16987823911288514⟩, ⟨false, 16987823911288514⟩⟩ ⟨⟨false, 139948660242958117⟩, ⟨false, 139948660242958117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G1B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G1B4_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1832020032617387187⟩, ⟨false, 1832020032617387187⟩⟩ ⟨⟨false, 16987823911288514⟩, ⟨false, 16987823911288514⟩⟩ ⟨⟨false, 139948660242958117⟩, ⟨false, 139948660242958117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G1B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G1B4_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1832020032617387187⟩, ⟨false, 1832020032617387187⟩⟩ ⟨⟨false, 16987823911288514⟩, ⟨false, 16987823911288514⟩⟩ ⟨⟨false, 139948660242958117⟩, ⟨false, 139948660242958117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S03G1B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G1B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1832020032617387187⟩, ⟨false, 1832020032617387187⟩⟩ ⟨⟨false, 16987823911288514⟩, ⟨false, 16987823911288514⟩⟩ ⟨⟨false, 139948660242958117⟩, ⟨false, 139948660242958117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S03G1B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1832020032617387187⟩, ⟨false, 1832020032617387187⟩⟩ ⟨⟨false, 16987823911288514⟩, ⟨false, 16987823911288514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G1B4.highPanels)) (congrArg₂ List.append supCol3N6To7S03G1B4_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1832020032617387187⟩, ⟨false, 1832020032617387187⟩⟩ ⟨⟨false, 16987823911288514⟩, ⟨false, 16987823911288514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G1B4.highPanels)) (congrArg₂ List.append supCol3N6To7S03G1B4_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1832020032617387187⟩, ⟨false, 1832020032617387187⟩⟩ ⟨⟨false, 16987823911288514⟩, ⟨false, 16987823911288514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S03G1B4.highPanels)) (congrArg₂ List.append supCol3N6To7S03G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1832020032617387187⟩, ⟨false, 1832020032617387187⟩⟩ ⟨⟨false, 16987823911288514⟩, ⟨false, 16987823911288514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S03G1B4.highPanels))) = []))))))))
    supCol3N6To7S03G1B4_fin

private theorem supCol3N6To7S03G1B5_bds :
    computeSubcellBounds ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B5 =
      some (⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩, ⟨⟨false, 1813351941550936743⟩, ⟨false, 1813351941550936743⟩⟩, ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩, ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B5_low0 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B5.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1813351941550936743⟩, ⟨false, 1813351941550936743⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G1B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨599, 5120⟩, [(⟨false, 3109466053945494⟩, ⟨false, 113108336558677597⟩), (⟨false, 3506883727528903⟩, ⟨false, 111175369099715487⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B5_low1 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B5.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1813351941550936743⟩, ⟨false, 1813351941550936743⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G1B5.lowPanels =
      [some ⟨⟨599, 5120⟩, ⟨7147, 25600⟩, [(⟨false, 17497105660556274⟩, ⟨false, 60221718595848915⟩), (⟨false, 16951196022762279⟩, ⟨false, 52482551018728088⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B5_low2 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B5.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1813351941550936743⟩, ⟨false, 1813351941550936743⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S03G1B5.lowPanels =
      [some ⟨⟨7147, 25600⟩, ⟨17, 50⟩, [(⟨false, 4923779822079586⟩, ⟨false, 4536758445704964⟩), (⟨false, 3735163273126999⟩, ⟨false, 3050852937874058⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B5_high0 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B5.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1813351941550936743⟩, ⟨false, 1813351941550936743⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G1B5.highPanels =
      [some ⟨⟨17, 50⟩, ⟨57, 100⟩, [⟨false, 2254393680864269⟩, ⟨false, 1137549287947875⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B5_high1 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B5.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1813351941550936743⟩, ⟨false, 1813351941550936743⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G1B5.highPanels =
      [some ⟨⟨57, 100⟩, ⟨10643, 14336⟩, [⟨false, 2772260983479876⟩, ⟨false, 1734530618111137⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B5_high2 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B5.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1813351941550936743⟩, ⟨false, 1813351941550936743⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S03G1B5.highPanels =
      [some ⟨⟨10643, 14336⟩, ⟨1023, 1024⟩, [⟨false, 17098593454715337⟩, ⟨false, 15311486002833344⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G1B5_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨599, 5120⟩, [(⟨false, 3109466053945494⟩, ⟨false, 113108336558677597⟩), (⟨false, 3506883727528903⟩, ⟨false, 111175369099715487⟩)]⟩,
      some ⟨⟨599, 5120⟩, ⟨7147, 25600⟩, [(⟨false, 17497105660556274⟩, ⟨false, 60221718595848915⟩), (⟨false, 16951196022762279⟩, ⟨false, 52482551018728088⟩)]⟩,
      some ⟨⟨7147, 25600⟩, ⟨17, 50⟩, [(⟨false, 4923779822079586⟩, ⟨false, 4536758445704964⟩), (⟨false, 3735163273126999⟩, ⟨false, 3050852937874058⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨57, 100⟩, [⟨false, 2254393680864269⟩, ⟨false, 1137549287947875⟩]⟩,
      some ⟨⟨57, 100⟩, ⟨10643, 14336⟩, [⟨false, 2772260983479876⟩, ⟨false, 1734530618111137⟩]⟩,
      some ⟨⟨10643, 14336⟩, ⟨1023, 1024⟩, [⟨false, 17098593454715337⟩, ⟨false, 15311486002833344⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G1B5_ok :
    checkSupportSubcellSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨183857, 200000⟩ ⟨751571, 800000⟩ supCol3N6To7S03G1B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S03G1B5_bds supCol3N6To7Sl03_a0_eq supCol3N6To7Sl03_endN_eq supCol3N6To7Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B5.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1813351941550936743⟩, ⟨false, 1813351941550936743⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G1B5.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G1B5_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B5.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1813351941550936743⟩, ⟨false, 1813351941550936743⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G1B5.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G1B5_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B5.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1813351941550936743⟩, ⟨false, 1813351941550936743⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S03G1B5.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G1B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B5.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1813351941550936743⟩, ⟨false, 1813351941550936743⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 141365427909466555⟩, ⟨false, 141365427909466555⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S03G1B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B5.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1813351941550936743⟩, ⟨false, 1813351941550936743⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G1B5.highPanels)) (congrArg₂ List.append supCol3N6To7S03G1B5_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B5.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1813351941550936743⟩, ⟨false, 1813351941550936743⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G1B5.highPanels)) (congrArg₂ List.append supCol3N6To7S03G1B5_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B5.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1813351941550936743⟩, ⟨false, 1813351941550936743⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S03G1B5.highPanels)) (congrArg₂ List.append supCol3N6To7S03G1B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G1B5.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1813351941550936743⟩, ⟨false, 1813351941550936743⟩⟩ ⟨⟨false, 17333516746954347⟩, ⟨false, 17333516746954347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S03G1B5.highPanels))) = []))))))))
    supCol3N6To7S03G1B5_fin

private theorem supCol3N6To7S03G1_ok :
    checkSupportHGroupSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ supCol3N6To7S03G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S03G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S03G1B0, supCol3N6To7S03G1B1, supCol3N6To7S03G1B2, supCol3N6To7S03G1B3, supCol3N6To7S03G1B4, supCol3N6To7S03G1B5] at hsc
  cases hsc with
  | head => exact supCol3N6To7S03G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N6To7S03G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N6To7S03G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N6To7S03G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N6To7S03G1B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N6To7S03G1B5_ok
            | tail _ hsc =>
              nomatch hsc

private theorem supCol3N6To7S03G2_head :
    checkSupportHGroupHeader ⟨477, 400⟩ supCol3N6To7S03G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G2B0_bds :
    computeSubcellBounds ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨751571, 800000⟩ ⟨303857, 320000⟩ supCol3N6To7S03G2B0 =
      some (⟨⟨false, 2435420904248861261⟩, ⟨false, 2435420904248861261⟩⟩, ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩, ⟨⟨false, 12077880941275827⟩, ⟨false, 12077880941275827⟩⟩, ⟨⟨false, 118003595992995433⟩, ⟨false, 118003595992995433⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B0.c
      ⟨⟨false, 2435420904248861261⟩, ⟨false, 2435420904248861261⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 12077880941275827⟩, ⟨false, 12077880941275827⟩⟩ ⟨⟨false, 118003595992995433⟩, ⟨false, 118003595992995433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 24598985307482624⟩, ⟨false, 176996219378078909⟩), (⟨false, 23716397405226026⟩, ⟨false, 165932817840421544⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B0.c
      ⟨⟨false, 2435420904248861261⟩, ⟨false, 2435420904248861261⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 12077880941275827⟩, ⟨false, 12077880941275827⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G2B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨5427, 7168⟩, [⟨false, 6677980921662729⟩, ⟨false, 4111291521613246⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B0.c
      ⟨⟨false, 2435420904248861261⟩, ⟨false, 2435420904248861261⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 12077880941275827⟩, ⟨false, 12077880941275827⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G2B0.highPanels =
      [some ⟨⟨5427, 7168⟩, ⟨1023, 1024⟩, [⟨false, 16264846661249544⟩, ⟨false, 14683427915096352⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨751571, 800000⟩ ⟨303857, 320000⟩ supCol3N6To7S03G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 24598985307482624⟩, ⟨false, 176996219378078909⟩), (⟨false, 23716397405226026⟩, ⟨false, 165932817840421544⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨5427, 7168⟩, [⟨false, 6677980921662729⟩, ⟨false, 4111291521613246⟩]⟩,
      some ⟨⟨5427, 7168⟩, ⟨1023, 1024⟩, [⟨false, 16264846661249544⟩, ⟨false, 14683427915096352⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G2B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨751571, 800000⟩ ⟨303857, 320000⟩ supCol3N6To7S03G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S03G2B0_bds supCol3N6To7Sl03_a0_eq supCol3N6To7Sl03_endN_eq supCol3N6To7Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B0.c ⟨⟨false, 2435420904248861261⟩, ⟨false, 2435420904248861261⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 12077880941275827⟩, ⟨false, 12077880941275827⟩⟩ ⟨⟨false, 118003595992995433⟩, ⟨false, 118003595992995433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G2B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G2B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B0.c ⟨⟨false, 2435420904248861261⟩, ⟨false, 2435420904248861261⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 12077880941275827⟩, ⟨false, 12077880941275827⟩⟩ ⟨⟨false, 118003595992995433⟩, ⟨false, 118003595992995433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S03G2B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B0.c ⟨⟨false, 2435420904248861261⟩, ⟨false, 2435420904248861261⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 12077880941275827⟩, ⟨false, 12077880941275827⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G2B0.highPanels)) (congrArg₂ List.append supCol3N6To7S03G2B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B0.c ⟨⟨false, 2435420904248861261⟩, ⟨false, 2435420904248861261⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 12077880941275827⟩, ⟨false, 12077880941275827⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G2B0.highPanels)) (congrArg₂ List.append supCol3N6To7S03G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B0.c ⟨⟨false, 2435420904248861261⟩, ⟨false, 2435420904248861261⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 12077880941275827⟩, ⟨false, 12077880941275827⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G2B0.highPanels))) = []))))))
    supCol3N6To7S03G2B0_fin

private theorem supCol3N6To7S03G2B1_bds :
    computeSubcellBounds ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨751571, 800000⟩ ⟨303857, 320000⟩ supCol3N6To7S03G2B1 =
      some (⟨⟨false, 2451517670800536279⟩, ⟨false, 2451517670800536279⟩⟩, ⟨⟨false, 2062833113479249325⟩, ⟨false, 2062833113479249325⟩⟩, ⟨⟨false, 14559957408344800⟩, ⟨false, 14559957408344800⟩⟩, ⟨⟨false, 129562679820388461⟩, ⟨false, 129562679820388461⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B1_low0 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B1.c
      ⟨⟨false, 2451517670800536279⟩, ⟨false, 2451517670800536279⟩⟩ ⟨⟨false, 2062833113479249325⟩, ⟨false, 2062833113479249325⟩⟩ ⟨⟨false, 14559957408344800⟩, ⟨false, 14559957408344800⟩⟩ ⟨⟨false, 129562679820388461⟩, ⟨false, 129562679820388461⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G2B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 15419334823938426⟩, ⟨false, 170078317800527578⟩), (⟨false, 15869414889232475⟩, ⟨false, 161777718333683727⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B1_low1 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B1.c
      ⟨⟨false, 2451517670800536279⟩, ⟨false, 2451517670800536279⟩⟩ ⟨⟨false, 2062833113479249325⟩, ⟨false, 2062833113479249325⟩⟩ ⟨⟨false, 14559957408344800⟩, ⟨false, 14559957408344800⟩⟩ ⟨⟨false, 129562679820388461⟩, ⟨false, 129562679820388461⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G2B1.lowPanels =
      [some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 9095436406407522⟩, ⟨false, 10800080749213706⟩), (⟨false, 7366294823628434⟩, ⟨false, 7730874202695188⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B1_high0 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B1.c
      ⟨⟨false, 2451517670800536279⟩, ⟨false, 2451517670800536279⟩⟩ ⟨⟨false, 2062833113479249325⟩, ⟨false, 2062833113479249325⟩⟩ ⟨⟨false, 14559957408344800⟩, ⟨false, 14559957408344800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G2B1.highPanels =
      [some ⟨⟨7, 20⟩, ⟨375, 512⟩, [⟨false, 4550163629246784⟩, ⟨false, 2541653386743075⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B1_high1 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B1.c
      ⟨⟨false, 2451517670800536279⟩, ⟨false, 2451517670800536279⟩⟩ ⟨⟨false, 2062833113479249325⟩, ⟨false, 2062833113479249325⟩⟩ ⟨⟨false, 14559957408344800⟩, ⟨false, 14559957408344800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G2B1.highPanels =
      [some ⟨⟨375, 512⟩, ⟨1023, 1024⟩, [⟨false, 15273832995624915⟩, ⟨false, 13391546076528831⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B1_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨751571, 800000⟩ ⟨303857, 320000⟩ supCol3N6To7S03G2B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 15419334823938426⟩, ⟨false, 170078317800527578⟩), (⟨false, 15869414889232475⟩, ⟨false, 161777718333683727⟩)]⟩,
      some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 9095436406407522⟩, ⟨false, 10800080749213706⟩), (⟨false, 7366294823628434⟩, ⟨false, 7730874202695188⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨375, 512⟩, [⟨false, 4550163629246784⟩, ⟨false, 2541653386743075⟩]⟩,
      some ⟨⟨375, 512⟩, ⟨1023, 1024⟩, [⟨false, 15273832995624915⟩, ⟨false, 13391546076528831⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G2B1_ok :
    checkSupportSubcellSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨751571, 800000⟩ ⟨303857, 320000⟩ supCol3N6To7S03G2B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S03G2B1_bds supCol3N6To7Sl03_a0_eq supCol3N6To7Sl03_endN_eq supCol3N6To7Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B1.c ⟨⟨false, 2451517670800536279⟩, ⟨false, 2451517670800536279⟩⟩ ⟨⟨false, 2062833113479249325⟩, ⟨false, 2062833113479249325⟩⟩ ⟨⟨false, 14559957408344800⟩, ⟨false, 14559957408344800⟩⟩ ⟨⟨false, 129562679820388461⟩, ⟨false, 129562679820388461⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G2B1.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G2B1_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B1.c ⟨⟨false, 2451517670800536279⟩, ⟨false, 2451517670800536279⟩⟩ ⟨⟨false, 2062833113479249325⟩, ⟨false, 2062833113479249325⟩⟩ ⟨⟨false, 14559957408344800⟩, ⟨false, 14559957408344800⟩⟩ ⟨⟨false, 129562679820388461⟩, ⟨false, 129562679820388461⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G2B1.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G2B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B1.c ⟨⟨false, 2451517670800536279⟩, ⟨false, 2451517670800536279⟩⟩ ⟨⟨false, 2062833113479249325⟩, ⟨false, 2062833113479249325⟩⟩ ⟨⟨false, 14559957408344800⟩, ⟨false, 14559957408344800⟩⟩ ⟨⟨false, 129562679820388461⟩, ⟨false, 129562679820388461⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G2B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B1.c ⟨⟨false, 2451517670800536279⟩, ⟨false, 2451517670800536279⟩⟩ ⟨⟨false, 2062833113479249325⟩, ⟨false, 2062833113479249325⟩⟩ ⟨⟨false, 14559957408344800⟩, ⟨false, 14559957408344800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G2B1.highPanels)) (congrArg₂ List.append supCol3N6To7S03G2B1_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B1.c ⟨⟨false, 2451517670800536279⟩, ⟨false, 2451517670800536279⟩⟩ ⟨⟨false, 2062833113479249325⟩, ⟨false, 2062833113479249325⟩⟩ ⟨⟨false, 14559957408344800⟩, ⟨false, 14559957408344800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G2B1.highPanels)) (congrArg₂ List.append supCol3N6To7S03G2B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B1.c ⟨⟨false, 2451517670800536279⟩, ⟨false, 2451517670800536279⟩⟩ ⟨⟨false, 2062833113479249325⟩, ⟨false, 2062833113479249325⟩⟩ ⟨⟨false, 14559957408344800⟩, ⟨false, 14559957408344800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G2B1.highPanels))) = []))))))
    supCol3N6To7S03G2B1_fin

private theorem supCol3N6To7S03G2B2_bds :
    computeSubcellBounds ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨751571, 800000⟩ ⟨303857, 320000⟩ supCol3N6To7S03G2B2 =
      some (⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩, ⟨⟨false, 1989918092607772340⟩, ⟨false, 1989918092607772340⟩⟩, ⟨⟨false, 16122025815841945⟩, ⟨false, 16122025815841945⟩⟩, ⟨⟨false, 136335726282258551⟩, ⟨false, 136335726282258551⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B2_low0 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B2.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1989918092607772340⟩, ⟨false, 1989918092607772340⟩⟩ ⟨⟨false, 16122025815841945⟩, ⟨false, 16122025815841945⟩⟩ ⟨⟨false, 136335726282258551⟩, ⟨false, 136335726282258551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G2B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨559, 2560⟩, [(⟨false, 13406614845776653⟩, ⟨false, 161974833674230782⟩), (⟨false, 14063867237524373⟩, ⟨false, 154884501488765965⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B2_low1 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B2.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1989918092607772340⟩, ⟨false, 1989918092607772340⟩⟩ ⟨⟨false, 16122025815841945⟩, ⟨false, 16122025815841945⟩⟩ ⟨⟨false, 136335726282258551⟩, ⟨false, 136335726282258551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G2B2.lowPanels =
      [some ⟨⟨559, 2560⟩, ⟨17, 50⟩, [(⟨false, 11685502627196835⟩, ⟨false, 15934938047020323⟩), (⟨false, 9798880089580015⟩, ⟨false, 11873810582802054⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B2_high0 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B2.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1989918092607772340⟩, ⟨false, 1989918092607772340⟩⟩ ⟨⟨false, 16122025815841945⟩, ⟨false, 16122025815841945⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G2B2.highPanels =
      [some ⟨⟨17, 50⟩, ⟨41, 64⟩, [⟨false, 2856685244954345⟩, ⟨false, 1470566423405442⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B2_high1 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B2.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1989918092607772340⟩, ⟨false, 1989918092607772340⟩⟩ ⟨⟨false, 16122025815841945⟩, ⟨false, 16122025815841945⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G2B2.highPanels =
      [some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 19657766083498596⟩, ⟨false, 17039624974495911⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B2_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨751571, 800000⟩ ⟨303857, 320000⟩ supCol3N6To7S03G2B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨559, 2560⟩, [(⟨false, 13406614845776653⟩, ⟨false, 161974833674230782⟩), (⟨false, 14063867237524373⟩, ⟨false, 154884501488765965⟩)]⟩,
      some ⟨⟨559, 2560⟩, ⟨17, 50⟩, [(⟨false, 11685502627196835⟩, ⟨false, 15934938047020323⟩), (⟨false, 9798880089580015⟩, ⟨false, 11873810582802054⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨41, 64⟩, [⟨false, 2856685244954345⟩, ⟨false, 1470566423405442⟩]⟩,
      some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 19657766083498596⟩, ⟨false, 17039624974495911⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G2B2_ok :
    checkSupportSubcellSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨751571, 800000⟩ ⟨303857, 320000⟩ supCol3N6To7S03G2B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S03G2B2_bds supCol3N6To7Sl03_a0_eq supCol3N6To7Sl03_endN_eq supCol3N6To7Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B2.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1989918092607772340⟩, ⟨false, 1989918092607772340⟩⟩ ⟨⟨false, 16122025815841945⟩, ⟨false, 16122025815841945⟩⟩ ⟨⟨false, 136335726282258551⟩, ⟨false, 136335726282258551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G2B2.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G2B2_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B2.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1989918092607772340⟩, ⟨false, 1989918092607772340⟩⟩ ⟨⟨false, 16122025815841945⟩, ⟨false, 16122025815841945⟩⟩ ⟨⟨false, 136335726282258551⟩, ⟨false, 136335726282258551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G2B2.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G2B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B2.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1989918092607772340⟩, ⟨false, 1989918092607772340⟩⟩ ⟨⟨false, 16122025815841945⟩, ⟨false, 16122025815841945⟩⟩ ⟨⟨false, 136335726282258551⟩, ⟨false, 136335726282258551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G2B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B2.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1989918092607772340⟩, ⟨false, 1989918092607772340⟩⟩ ⟨⟨false, 16122025815841945⟩, ⟨false, 16122025815841945⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G2B2.highPanels)) (congrArg₂ List.append supCol3N6To7S03G2B2_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B2.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1989918092607772340⟩, ⟨false, 1989918092607772340⟩⟩ ⟨⟨false, 16122025815841945⟩, ⟨false, 16122025815841945⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G2B2.highPanels)) (congrArg₂ List.append supCol3N6To7S03G2B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B2.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1989918092607772340⟩, ⟨false, 1989918092607772340⟩⟩ ⟨⟨false, 16122025815841945⟩, ⟨false, 16122025815841945⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G2B2.highPanels))) = []))))))
    supCol3N6To7S03G2B2_fin

private theorem supCol3N6To7S03G2B3_bds :
    computeSubcellBounds ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨751571, 800000⟩ ⟨303857, 320000⟩ supCol3N6To7S03G2B3 =
      some (⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩, ⟨⟨false, 1920743756547902144⟩, ⟨false, 1920743756547902144⟩⟩, ⟨⟨false, 16975629851297306⟩, ⟨false, 16975629851297306⟩⟩, ⟨⟨false, 139898422828159847⟩, ⟨false, 139898422828159847⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B3_low0 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B3.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1920743756547902144⟩, ⟨false, 1920743756547902144⟩⟩ ⟨⟨false, 16975629851297306⟩, ⟨false, 16975629851297306⟩⟩ ⟨⟨false, 139898422828159847⟩, ⟨false, 139898422828159847⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G2B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1757, 12800⟩, [(⟨false, 4692623584343673⟩, ⟨false, 126708732104097258⟩), (⟨false, 5228565457377683⟩, ⟨false, 123869914599341653⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B3_low1 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B3.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1920743756547902144⟩, ⟨false, 1920743756547902144⟩⟩ ⟨⟨false, 16975629851297306⟩, ⟨false, 16975629851297306⟩⟩ ⟨⟨false, 139898422828159847⟩, ⟨false, 139898422828159847⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G2B3.lowPanels =
      [some ⟨⟨1757, 12800⟩, ⟨3833, 12800⟩, [(⟨false, 17612153980093846⟩, ⟨false, 48666585466696639⟩), (⟨false, 16549524470245561⟩, ⟨false, 41220820954845231⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B3_low2 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B3.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1920743756547902144⟩, ⟨false, 1920743756547902144⟩⟩ ⟨⟨false, 16975629851297306⟩, ⟨false, 16975629851297306⟩⟩ ⟨⟨false, 139898422828159847⟩, ⟨false, 139898422828159847⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S03G2B3.lowPanels =
      [some ⟨⟨3833, 12800⟩, ⟨17, 50⟩, [(⟨false, 3096331805706927⟩, ⟨false, 2495391013626408⟩), (⟨false, 2289182992834100⟩, ⟨false, 1622292495764671⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B3_high0 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B3.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1920743756547902144⟩, ⟨false, 1920743756547902144⟩⟩ ⟨⟨false, 16975629851297306⟩, ⟨false, 16975629851297306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G2B3.highPanels =
      [some ⟨⟨17, 50⟩, ⟨59, 100⟩, [⟨false, 2402182157094700⟩, ⟨false, 1220535182619773⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B3_high1 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B3.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1920743756547902144⟩, ⟨false, 1920743756547902144⟩⟩ ⟨⟨false, 16975629851297306⟩, ⟨false, 16975629851297306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G2B3.highPanels =
      [some ⟨⟨59, 100⟩, ⟨11775, 14336⟩, [⟨false, 7828861816202962⟩, ⟨false, 5809579345805752⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B3_high2 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B3.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1920743756547902144⟩, ⟨false, 1920743756547902144⟩⟩ ⟨⟨false, 16975629851297306⟩, ⟨false, 16975629851297306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S03G2B3.highPanels =
      [some ⟨⟨11775, 14336⟩, ⟨1023, 1024⟩, [⟨false, 12011775686783145⟩, ⟨false, 11244487018791864⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B3_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨751571, 800000⟩ ⟨303857, 320000⟩ supCol3N6To7S03G2B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1757, 12800⟩, [(⟨false, 4692623584343673⟩, ⟨false, 126708732104097258⟩), (⟨false, 5228565457377683⟩, ⟨false, 123869914599341653⟩)]⟩,
      some ⟨⟨1757, 12800⟩, ⟨3833, 12800⟩, [(⟨false, 17612153980093846⟩, ⟨false, 48666585466696639⟩), (⟨false, 16549524470245561⟩, ⟨false, 41220820954845231⟩)]⟩,
      some ⟨⟨3833, 12800⟩, ⟨17, 50⟩, [(⟨false, 3096331805706927⟩, ⟨false, 2495391013626408⟩), (⟨false, 2289182992834100⟩, ⟨false, 1622292495764671⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨59, 100⟩, [⟨false, 2402182157094700⟩, ⟨false, 1220535182619773⟩]⟩,
      some ⟨⟨59, 100⟩, ⟨11775, 14336⟩, [⟨false, 7828861816202962⟩, ⟨false, 5809579345805752⟩]⟩,
      some ⟨⟨11775, 14336⟩, ⟨1023, 1024⟩, [⟨false, 12011775686783145⟩, ⟨false, 11244487018791864⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G2B3_ok :
    checkSupportSubcellSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨751571, 800000⟩ ⟨303857, 320000⟩ supCol3N6To7S03G2B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S03G2B3_bds supCol3N6To7Sl03_a0_eq supCol3N6To7Sl03_endN_eq supCol3N6To7Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B3.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1920743756547902144⟩, ⟨false, 1920743756547902144⟩⟩ ⟨⟨false, 16975629851297306⟩, ⟨false, 16975629851297306⟩⟩ ⟨⟨false, 139898422828159847⟩, ⟨false, 139898422828159847⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G2B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G2B3_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B3.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1920743756547902144⟩, ⟨false, 1920743756547902144⟩⟩ ⟨⟨false, 16975629851297306⟩, ⟨false, 16975629851297306⟩⟩ ⟨⟨false, 139898422828159847⟩, ⟨false, 139898422828159847⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G2B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G2B3_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B3.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1920743756547902144⟩, ⟨false, 1920743756547902144⟩⟩ ⟨⟨false, 16975629851297306⟩, ⟨false, 16975629851297306⟩⟩ ⟨⟨false, 139898422828159847⟩, ⟨false, 139898422828159847⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S03G2B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G2B3_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B3.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1920743756547902144⟩, ⟨false, 1920743756547902144⟩⟩ ⟨⟨false, 16975629851297306⟩, ⟨false, 16975629851297306⟩⟩ ⟨⟨false, 139898422828159847⟩, ⟨false, 139898422828159847⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S03G2B3.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B3.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1920743756547902144⟩, ⟨false, 1920743756547902144⟩⟩ ⟨⟨false, 16975629851297306⟩, ⟨false, 16975629851297306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G2B3.highPanels)) (congrArg₂ List.append supCol3N6To7S03G2B3_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B3.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1920743756547902144⟩, ⟨false, 1920743756547902144⟩⟩ ⟨⟨false, 16975629851297306⟩, ⟨false, 16975629851297306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G2B3.highPanels)) (congrArg₂ List.append supCol3N6To7S03G2B3_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B3.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1920743756547902144⟩, ⟨false, 1920743756547902144⟩⟩ ⟨⟨false, 16975629851297306⟩, ⟨false, 16975629851297306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S03G2B3.highPanels)) (congrArg₂ List.append supCol3N6To7S03G2B3_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B3.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1920743756547902144⟩, ⟨false, 1920743756547902144⟩⟩ ⟨⟨false, 16975629851297306⟩, ⟨false, 16975629851297306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S03G2B3.highPanels))) = []))))))))
    supCol3N6To7S03G2B3_fin

private theorem supCol3N6To7S03G2B4_bds :
    computeSubcellBounds ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨751571, 800000⟩ ⟨303857, 320000⟩ supCol3N6To7S03G2B4 =
      some (⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩, ⟨⟨false, 1890580332067637521⟩, ⟨false, 1890580332067637521⟩⟩, ⟨⟨false, 17276660449751065⟩, ⟨false, 17276660449751065⟩⟩, ⟨⟨false, 141133388538320738⟩, ⟨false, 141133388538320738⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B4_low0 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B4.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1890580332067637521⟩, ⟨false, 1890580332067637521⟩⟩ ⟨⟨false, 17276660449751065⟩, ⟨false, 17276660449751065⟩⟩ ⟨⟨false, 141133388538320738⟩, ⟨false, 141133388538320738⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G2B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4433, 51200⟩, [(⟨false, 1349963066841615⟩, ⟨false, 88837589822707176⟩), (⟨false, 1545580680994889⟩, ⟨false, 87953406027853508⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B4_low1 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B4.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1890580332067637521⟩, ⟨false, 1890580332067637521⟩⟩ ⟨⟨false, 17276660449751065⟩, ⟨false, 17276660449751065⟩⟩ ⟨⟨false, 141133388538320738⟩, ⟨false, 141133388538320738⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G2B4.lowPanels =
      [some ⟨⟨4433, 51200⟩, ⟨12737, 51200⟩, [(⟨false, 15933158679473763⟩, ⟨false, 79967275093167544⟩), (⟨false, 16069968435063889⟩, ⟨false, 72335857474939389⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B4_low2 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B4.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1890580332067637521⟩, ⟨false, 1890580332067637521⟩⟩ ⟨⟨false, 17276660449751065⟩, ⟨false, 17276660449751065⟩⟩ ⟨⟨false, 141133388538320738⟩, ⟨false, 141133388538320738⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S03G2B4.lowPanels =
      [some ⟨⟨12737, 51200⟩, ⟨17, 50⟩, [(⟨false, 8210508938799994⟩, ⟨false, 9057650242753748⟩), (⟨false, 6542719940967221⟩, ⟨false, 6414604252013763⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B4_high0 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B4.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1890580332067637521⟩, ⟨false, 1890580332067637521⟩⟩ ⟨⟨false, 17276660449751065⟩, ⟨false, 17276660449751065⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G2B4.highPanels =
      [some ⟨⟨17, 50⟩, ⟨11, 20⟩, [⟨false, 2230925917007727⟩, ⟨false, 1135138765772732⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B4_high1 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B4.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1890580332067637521⟩, ⟨false, 1890580332067637521⟩⟩ ⟨⟨false, 17276660449751065⟩, ⟨false, 17276660449751065⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G2B4.highPanels =
      [some ⟨⟨11, 20⟩, ⟨369, 512⟩, [⟨false, 1991099837459580⟩, ⟨false, 1167063554626599⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B4_high2 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B4.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1890580332067637521⟩, ⟨false, 1890580332067637521⟩⟩ ⟨⟨false, 17276660449751065⟩, ⟨false, 17276660449751065⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S03G2B4.highPanels =
      [some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 17942205865673095⟩, ⟨false, 15905222029394977⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G2B4_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨751571, 800000⟩ ⟨303857, 320000⟩ supCol3N6To7S03G2B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4433, 51200⟩, [(⟨false, 1349963066841615⟩, ⟨false, 88837589822707176⟩), (⟨false, 1545580680994889⟩, ⟨false, 87953406027853508⟩)]⟩,
      some ⟨⟨4433, 51200⟩, ⟨12737, 51200⟩, [(⟨false, 15933158679473763⟩, ⟨false, 79967275093167544⟩), (⟨false, 16069968435063889⟩, ⟨false, 72335857474939389⟩)]⟩,
      some ⟨⟨12737, 51200⟩, ⟨17, 50⟩, [(⟨false, 8210508938799994⟩, ⟨false, 9057650242753748⟩), (⟨false, 6542719940967221⟩, ⟨false, 6414604252013763⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨11, 20⟩, [⟨false, 2230925917007727⟩, ⟨false, 1135138765772732⟩]⟩,
      some ⟨⟨11, 20⟩, ⟨369, 512⟩, [⟨false, 1991099837459580⟩, ⟨false, 1167063554626599⟩]⟩,
      some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 17942205865673095⟩, ⟨false, 15905222029394977⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G2B4_ok :
    checkSupportSubcellSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨751571, 800000⟩ ⟨303857, 320000⟩ supCol3N6To7S03G2B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S03G2B4_bds supCol3N6To7Sl03_a0_eq supCol3N6To7Sl03_endN_eq supCol3N6To7Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1890580332067637521⟩, ⟨false, 1890580332067637521⟩⟩ ⟨⟨false, 17276660449751065⟩, ⟨false, 17276660449751065⟩⟩ ⟨⟨false, 141133388538320738⟩, ⟨false, 141133388538320738⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G2B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G2B4_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1890580332067637521⟩, ⟨false, 1890580332067637521⟩⟩ ⟨⟨false, 17276660449751065⟩, ⟨false, 17276660449751065⟩⟩ ⟨⟨false, 141133388538320738⟩, ⟨false, 141133388538320738⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G2B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G2B4_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1890580332067637521⟩, ⟨false, 1890580332067637521⟩⟩ ⟨⟨false, 17276660449751065⟩, ⟨false, 17276660449751065⟩⟩ ⟨⟨false, 141133388538320738⟩, ⟨false, 141133388538320738⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S03G2B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G2B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1890580332067637521⟩, ⟨false, 1890580332067637521⟩⟩ ⟨⟨false, 17276660449751065⟩, ⟨false, 17276660449751065⟩⟩ ⟨⟨false, 141133388538320738⟩, ⟨false, 141133388538320738⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S03G2B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1890580332067637521⟩, ⟨false, 1890580332067637521⟩⟩ ⟨⟨false, 17276660449751065⟩, ⟨false, 17276660449751065⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G2B4.highPanels)) (congrArg₂ List.append supCol3N6To7S03G2B4_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1890580332067637521⟩, ⟨false, 1890580332067637521⟩⟩ ⟨⟨false, 17276660449751065⟩, ⟨false, 17276660449751065⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G2B4.highPanels)) (congrArg₂ List.append supCol3N6To7S03G2B4_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1890580332067637521⟩, ⟨false, 1890580332067637521⟩⟩ ⟨⟨false, 17276660449751065⟩, ⟨false, 17276660449751065⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S03G2B4.highPanels)) (congrArg₂ List.append supCol3N6To7S03G2B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G2B4.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 1890580332067637521⟩, ⟨false, 1890580332067637521⟩⟩ ⟨⟨false, 17276660449751065⟩, ⟨false, 17276660449751065⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S03G2B4.highPanels))) = []))))))))
    supCol3N6To7S03G2B4_fin

private theorem supCol3N6To7S03G2_ok :
    checkSupportHGroupSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ supCol3N6To7S03G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S03G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S03G2B0, supCol3N6To7S03G2B1, supCol3N6To7S03G2B2, supCol3N6To7S03G2B3, supCol3N6To7S03G2B4] at hsc
  cases hsc with
  | head => exact supCol3N6To7S03G2B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N6To7S03G2B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N6To7S03G2B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N6To7S03G2B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N6To7S03G2B4_ok
          | tail _ hsc =>
            nomatch hsc

private theorem supCol3N6To7S03G3_head :
    checkSupportHGroupHeader ⟨477, 400⟩ supCol3N6To7S03G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G3B0_bds :
    computeSubcellBounds ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨303857, 320000⟩ ⟨383857, 400000⟩ supCol3N6To7S03G3B0 =
      some (⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩, ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩, ⟨⟨false, 16666284601600679⟩, ⟨false, 16666284601600679⟩⟩, ⟨⟨false, 138617884557092344⟩, ⟨false, 138617884557092344⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G3B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G3B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16666284601600679⟩, ⟨false, 16666284601600679⟩⟩ ⟨⟨false, 138617884557092344⟩, ⟨false, 138617884557092344⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4033, 25600⟩, [(⟨false, 6586883152258181⟩, ⟨false, 138268065077127446⟩), (⟨false, 7242242202719151⟩, ⟨false, 134408173106066604⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G3B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G3B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16666284601600679⟩, ⟨false, 16666284601600679⟩⟩ ⟨⟨false, 138617884557092344⟩, ⟨false, 138617884557092344⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G3B0.lowPanels =
      [some ⟨⟨4033, 25600⟩, ⟨17, 50⟩, [(⟨false, 18675878714298584⟩, ⟨false, 39611384138031829⟩), (⟨false, 16710770717260304⟩, ⟨false, 32315981706058384⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G3B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G3B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16666284601600679⟩, ⟨false, 16666284601600679⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G3B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨3, 5⟩, [⟨false, 2447835405538260⟩, ⟨false, 1240483089835670⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G3B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G3B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16666284601600679⟩, ⟨false, 16666284601600679⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G3B0.highPanels =
      [some ⟨⟨3, 5⟩, ⟨3439, 3584⟩, [⟨false, 18991972209841993⟩, ⟨false, 16246205218335860⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G3B0_high2 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G3B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16666284601600679⟩, ⟨false, 16666284601600679⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S03G3B0.highPanels =
      [some ⟨⟨3439, 3584⟩, ⟨1023, 1024⟩, [⟨false, 923469862420764⟩, ⟨false, 920216541247877⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G3B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨303857, 320000⟩ ⟨383857, 400000⟩ supCol3N6To7S03G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4033, 25600⟩, [(⟨false, 6586883152258181⟩, ⟨false, 138268065077127446⟩), (⟨false, 7242242202719151⟩, ⟨false, 134408173106066604⟩)]⟩,
      some ⟨⟨4033, 25600⟩, ⟨17, 50⟩, [(⟨false, 18675878714298584⟩, ⟨false, 39611384138031829⟩), (⟨false, 16710770717260304⟩, ⟨false, 32315981706058384⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨3, 5⟩, [⟨false, 2447835405538260⟩, ⟨false, 1240483089835670⟩]⟩,
      some ⟨⟨3, 5⟩, ⟨3439, 3584⟩, [⟨false, 18991972209841993⟩, ⟨false, 16246205218335860⟩]⟩,
      some ⟨⟨3439, 3584⟩, ⟨1023, 1024⟩, [⟨false, 923469862420764⟩, ⟨false, 920216541247877⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G3B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨303857, 320000⟩ ⟨383857, 400000⟩ supCol3N6To7S03G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S03G3B0_bds supCol3N6To7Sl03_a0_eq supCol3N6To7Sl03_endN_eq supCol3N6To7Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G3B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16666284601600679⟩, ⟨false, 16666284601600679⟩⟩ ⟨⟨false, 138617884557092344⟩, ⟨false, 138617884557092344⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G3B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G3B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G3B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16666284601600679⟩, ⟨false, 16666284601600679⟩⟩ ⟨⟨false, 138617884557092344⟩, ⟨false, 138617884557092344⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G3B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G3B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16666284601600679⟩, ⟨false, 16666284601600679⟩⟩ ⟨⟨false, 138617884557092344⟩, ⟨false, 138617884557092344⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G3B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16666284601600679⟩, ⟨false, 16666284601600679⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G3B0.highPanels)) (congrArg₂ List.append supCol3N6To7S03G3B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G3B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16666284601600679⟩, ⟨false, 16666284601600679⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G3B0.highPanels)) (congrArg₂ List.append supCol3N6To7S03G3B0_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G3B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16666284601600679⟩, ⟨false, 16666284601600679⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S03G3B0.highPanels)) (congrArg₂ List.append supCol3N6To7S03G3B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G3B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16666284601600679⟩, ⟨false, 16666284601600679⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S03G3B0.highPanels))) = []))))))))
    supCol3N6To7S03G3B0_fin

private theorem supCol3N6To7S03G3_ok :
    checkSupportHGroupSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ supCol3N6To7S03G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S03G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S03G3B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S03G3B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N6To7S03G4_head :
    checkSupportHGroupHeader ⟨477, 400⟩ supCol3N6To7S03G4 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G4B0_bds :
    computeSubcellBounds ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩ ⟨false, 2456896948143326205⟩
      ⟨383857, 400000⟩ ⟨1, 1⟩ supCol3N6To7S03G4B0 =
      some (⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩, ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩, ⟨⟨false, 16049388630835791⟩, ⟨false, 16049388630835791⟩⟩, ⟨⟨false, 136028251801907768⟩, ⟨false, 136028251801907768⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G4B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G4B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16049388630835791⟩, ⟨false, 16049388630835791⟩⟩ ⟨⟨false, 136028251801907768⟩, ⟨false, 136028251801907768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G4B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨559, 2560⟩, [(⟨false, 13378181183491947⟩, ⟨false, 161974833674230782⟩), (⟨false, 14033994321102023⟩, ⟨false, 154884501488765965⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G4B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G4B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16049388630835791⟩, ⟨false, 16049388630835791⟩⟩ ⟨⟨false, 136028251801907768⟩, ⟨false, 136028251801907768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G4B0.lowPanels =
      [some ⟨⟨559, 2560⟩, ⟨17, 50⟩, [(⟨false, 11673055436642785⟩, ⟨false, 15934938047020323⟩), (⟨false, 9791524775317260⟩, ⟨false, 11873810582802054⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G4B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G4B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16049388630835791⟩, ⟨false, 16049388630835791⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S03G4B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨41, 64⟩, [⟨false, 2849345857905896⟩, ⟨false, 1466422885577670⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G4B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G4B0.c
      ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16049388630835791⟩, ⟨false, 16049388630835791⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S03G4B0.highPanels =
      [some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 19657766083498596⟩, ⟨false, 17039624974495911⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S03G4B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨383857, 400000⟩ ⟨1, 1⟩ supCol3N6To7S03G4B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨559, 2560⟩, [(⟨false, 13378181183491947⟩, ⟨false, 161974833674230782⟩), (⟨false, 14033994321102023⟩, ⟨false, 154884501488765965⟩)]⟩,
      some ⟨⟨559, 2560⟩, ⟨17, 50⟩, [(⟨false, 11673055436642785⟩, ⟨false, 15934938047020323⟩), (⟨false, 9791524775317260⟩, ⟨false, 11873810582802054⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨41, 64⟩, [⟨false, 2849345857905896⟩, ⟨false, 1466422885577670⟩]⟩,
      some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 19657766083498596⟩, ⟨false, 17039624974495911⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S03G4B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ ⟨383857, 400000⟩ ⟨1, 1⟩ supCol3N6To7S03G4B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S03G4B0_bds supCol3N6To7Sl03_a0_eq supCol3N6To7Sl03_endN_eq supCol3N6To7Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G4B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16049388630835791⟩, ⟨false, 16049388630835791⟩⟩ ⟨⟨false, 136028251801907768⟩, ⟨false, 136028251801907768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G4B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G4B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G4B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16049388630835791⟩, ⟨false, 16049388630835791⟩⟩ ⟨⟨false, 136028251801907768⟩, ⟨false, 136028251801907768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G4B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S03G4B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G4B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16049388630835791⟩, ⟨false, 16049388630835791⟩⟩ ⟨⟨false, 136028251801907768⟩, ⟨false, 136028251801907768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G4B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G4B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16049388630835791⟩, ⟨false, 16049388630835791⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S03G4B0.highPanels)) (congrArg₂ List.append supCol3N6To7S03G4B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G4B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16049388630835791⟩, ⟨false, 16049388630835791⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S03G4B0.highPanels)) (congrArg₂ List.append supCol3N6To7S03G4B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ supCol3N6To7S03G4B0.c ⟨⟨false, 2456896948143326205⟩, ⟨false, 2456896948143326205⟩⟩ ⟨⟨false, 2080762978701415313⟩, ⟨false, 2080762978701415313⟩⟩ ⟨⟨false, 16049388630835791⟩, ⟨false, 16049388630835791⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S03G4B0.highPanels))) = []))))))
    supCol3N6To7S03G4B0_fin

private theorem supCol3N6To7S03G4_ok :
    checkSupportHGroupSpec [6, 7] ⟨951, 800⟩ ⟨477, 400⟩ ⟨13, 5⟩ ⟨469259203, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2456896948143326205⟩ supCol3N6To7S03G4 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S03G4_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S03G4B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S03G4B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip03_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip03 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip03_head supCol3N6To7Strip03_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S03G0, supCol3N6To7S03G1, supCol3N6To7S03G2, supCol3N6To7S03G3, supCol3N6To7S03G4] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S03G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N6To7S03G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N6To7S03G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N6To7S03G3_ok
        | tail _ hgrp =>
          cases hgrp with
          | head => exact supCol3N6To7S03G4_ok
          | tail _ hgrp =>
            nomatch hgrp

end BerryEsseen
