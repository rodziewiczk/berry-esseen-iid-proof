module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.Compact10To11.OwnCapB0Data

@[expose] public section

namespace BerryEsseen

private theorem ownCap1011B0Sl03_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Sl03_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Sl03_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip45_dbase :
    computeStripDBaseHi ownCap1011B0Strip45.rhoLo ownCap1011B0Strip45.rhoHi ownCap1011B0Strip45.R
      ownCap1011B0Strip45.bRhoHiHi ownCap1011B0Strip45.bRhoLoHi ownCap1011B0Strip45.sRhoLo = some ⟨false, 2354212673013137359⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip45_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip45 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S45G0_head :
    checkSupportHGroupHeader ⟨17, 16⟩ ownCap1011B0S45G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S45G0B0_bds :
    computeSubcellBounds ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ⟨489726997829, 500000000000⟩ ⟨false, 2354212673013137359⟩
      ⟨16, 17⟩ ⟨1, 1⟩ ownCap1011B0S45G0B0 =
      some (⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩, ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩, ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩, ⟨⟨false, 79128118095209841⟩, ⟨false, 79128118095209841⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S45G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c
      ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 79128118095209841⟩, ⟨false, 79128118095209841⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S45G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2262532440934199⟩, ⟨false, 94376189743175823⟩), (⟨false, 2419821631374444⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S45G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c
      ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 79128118095209841⟩, ⟨false, 79128118095209841⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S45G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6903027368315633⟩, ⟨false, 34165297818867432⟩), (⟨false, 6723480085233775⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S45G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c
      ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 79128118095209841⟩, ⟨false, 79128118095209841⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S45G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3320026922068640⟩, ⟨false, 4585195693079915⟩), (⟨false, 2697810990015257⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S45G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c
      ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S45G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 160263418432555⟩, ⟨false, 88923481192048⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S45G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c
      ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S45G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 511629576712069⟩, ⟨false, 335765710210250⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S45G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c
      ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S45G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨52349, 65536⟩, [⟨false, 1634262585661949⟩, ⟨false, 1304832076177521⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S45G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c
      ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S45G0B0.highPanels =
      [some ⟨⟨52349, 65536⟩, ⟨280833, 327680⟩, [⟨false, 3585841660563578⟩, ⟨false, 3196879382714599⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S45G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c
      ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S45G0B0.highPanels =
      [some ⟨⟨280833, 327680⟩, ⟨299921, 327680⟩, [⟨false, 4839483749472744⟩, ⟨false, 4626041363445067⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S45G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c
      ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S45G0B0.highPanels =
      [some ⟨⟨299921, 327680⟩, ⟨319009, 327680⟩, [⟨false, 3411304355525132⟩, ⟨false, 3380629759839352⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S45G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c
      ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S45G0B0.highPanels =
      [some ⟨⟨319009, 327680⟩, ⟨1023, 1024⟩, [⟨false, 403073761039334⟩, ⟨false, 403063031749419⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S45G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ⟨489726997829, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨16, 17⟩ ⟨1, 1⟩ ownCap1011B0S45G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2262532440934199⟩, ⟨false, 94376189743175823⟩), (⟨false, 2419821631374444⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 6903027368315633⟩, ⟨false, 34165297818867432⟩), (⟨false, 6723480085233775⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3320026922068640⟩, ⟨false, 4585195693079915⟩), (⟨false, 2697810990015257⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 160263418432555⟩, ⟨false, 88923481192048⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 511629576712069⟩, ⟨false, 335765710210250⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨52349, 65536⟩, [⟨false, 1634262585661949⟩, ⟨false, 1304832076177521⟩]⟩,
      some ⟨⟨52349, 65536⟩, ⟨280833, 327680⟩, [⟨false, 3585841660563578⟩, ⟨false, 3196879382714599⟩]⟩,
      some ⟨⟨280833, 327680⟩, ⟨299921, 327680⟩, [⟨false, 4839483749472744⟩, ⟨false, 4626041363445067⟩]⟩,
      some ⟨⟨299921, 327680⟩, ⟨319009, 327680⟩, [⟨false, 3411304355525132⟩, ⟨false, 3380629759839352⟩]⟩,
      some ⟨⟨319009, 327680⟩, ⟨1023, 1024⟩, [⟨false, 403073761039334⟩, ⟨false, 403063031749419⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S45G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ⟨489726997829, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2354212673013137359⟩ ⟨16, 17⟩ ⟨1, 1⟩ ownCap1011B0S45G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S45G0B0_bds ownCap1011B0Sl03_a0_eq ownCap1011B0Sl03_endN_eq ownCap1011B0Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 79128118095209841⟩, ⟨false, 79128118095209841⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S45G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S45G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 79128118095209841⟩, ⟨false, 79128118095209841⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S45G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S45G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 79128118095209841⟩, ⟨false, 79128118095209841⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S45G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S45G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 79128118095209841⟩, ⟨false, 79128118095209841⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S45G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S45G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S45G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S45G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S45G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S45G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S45G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S45G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S45G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S45G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S45G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S45G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S45G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S45G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S45G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ownCap1011B0S45G0B0.c ⟨⟨false, 2354212673013137359⟩, ⟨false, 2354212673013137359⟩⟩ ⟨⟨false, 1433174075704359556⟩, ⟨false, 1433174075704359556⟩⟩ ⟨⟨false, 5430776551804020⟩, ⟨false, 5430776551804020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S45G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S45G0B0_fin

private theorem ownCap1011B0S45G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨53, 50⟩ ⟨17, 16⟩ ⟨23, 10⟩ ⟨489726997829, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2354212673013137359⟩ ownCap1011B0S45G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S45G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S45G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S45G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip45_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip45 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip45_head ownCap1011B0Strip45_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S45G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S45G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip46_dbase :
    computeStripDBaseHi ownCap1011B0Strip46.rhoLo ownCap1011B0Strip46.rhoHi ownCap1011B0Strip46.R
      ownCap1011B0Strip46.bRhoHiHi ownCap1011B0Strip46.bRhoLoHi ownCap1011B0Strip46.sRhoLo = some ⟨false, 2356161138731627002⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip46_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip46 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S46G0_head :
    checkSupportHGroupHeader ⟨213, 200⟩ ownCap1011B0S46G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S46G0B0_bds :
    computeSubcellBounds ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ⟨97864402027, 100000000000⟩ ⟨false, 2356161138731627002⟩
      ⟨200, 213⟩ ⟨1, 1⟩ ownCap1011B0S46G0B0 =
      some (⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩, ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩, ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩, ⟨⟨false, 80723005210880028⟩, ⟨false, 80723005210880028⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S46G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c
      ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 80723005210880028⟩, ⟨false, 80723005210880028⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S46G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2304739825361176⟩, ⟨false, 94376189743175823⟩), (⟨false, 2464988453008363⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S46G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c
      ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 80723005210880028⟩, ⟨false, 80723005210880028⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S46G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 7008283402533265⟩, ⟨false, 34165297818867432⟩), (⟨false, 6826417638158781⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S46G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c
      ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 80723005210880028⟩, ⟨false, 80723005210880028⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S46G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3360449421365874⟩, ⟨false, 4585195693079915⟩), (⟨false, 2730776731400441⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S46G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c
      ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S46G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 162133401882217⟩, ⟨false, 90016846003808⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S46G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c
      ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S46G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 534443629560969⟩, ⟨false, 351190693637400⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S46G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c
      ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S46G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨52349, 65536⟩, [⟨false, 1666656243623036⟩, ⟨false, 1333171070853194⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S46G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c
      ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S46G0B0.highPanels =
      [some ⟨⟨52349, 65536⟩, ⟨280833, 327680⟩, [⟨false, 3632542737567318⟩, ⟨false, 3242547238985583⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S46G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c
      ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S46G0B0.highPanels =
      [some ⟨⟨280833, 327680⟩, ⟨299921, 327680⟩, [⟨false, 4876831925470682⟩, ⟨false, 4665210400357052⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S46G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c
      ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S46G0B0.highPanels =
      [some ⟨⟨299921, 327680⟩, ⟨319009, 327680⟩, [⟨false, 3422087875438276⟩, ⟨false, 3392358288731003⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S46G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c
      ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S46G0B0.highPanels =
      [some ⟨⟨319009, 327680⟩, ⟨1023, 1024⟩, [⟨false, 403108295997589⟩, ⟨false, 403101016894597⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S46G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ⟨97864402027, 100000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨200, 213⟩ ⟨1, 1⟩ ownCap1011B0S46G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2304739825361176⟩, ⟨false, 94376189743175823⟩), (⟨false, 2464988453008363⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 7008283402533265⟩, ⟨false, 34165297818867432⟩), (⟨false, 6826417638158781⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3360449421365874⟩, ⟨false, 4585195693079915⟩), (⟨false, 2730776731400441⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 162133401882217⟩, ⟨false, 90016846003808⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 534443629560969⟩, ⟨false, 351190693637400⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨52349, 65536⟩, [⟨false, 1666656243623036⟩, ⟨false, 1333171070853194⟩]⟩,
      some ⟨⟨52349, 65536⟩, ⟨280833, 327680⟩, [⟨false, 3632542737567318⟩, ⟨false, 3242547238985583⟩]⟩,
      some ⟨⟨280833, 327680⟩, ⟨299921, 327680⟩, [⟨false, 4876831925470682⟩, ⟨false, 4665210400357052⟩]⟩,
      some ⟨⟨299921, 327680⟩, ⟨319009, 327680⟩, [⟨false, 3422087875438276⟩, ⟨false, 3392358288731003⟩]⟩,
      some ⟨⟨319009, 327680⟩, ⟨1023, 1024⟩, [⟨false, 403108295997589⟩, ⟨false, 403101016894597⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S46G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ⟨97864402027, 100000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2356161138731627002⟩ ⟨200, 213⟩ ⟨1, 1⟩ ownCap1011B0S46G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S46G0B0_bds ownCap1011B0Sl03_a0_eq ownCap1011B0Sl03_endN_eq ownCap1011B0Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 80723005210880028⟩, ⟨false, 80723005210880028⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S46G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S46G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 80723005210880028⟩, ⟨false, 80723005210880028⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S46G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S46G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 80723005210880028⟩, ⟨false, 80723005210880028⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S46G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S46G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 80723005210880028⟩, ⟨false, 80723005210880028⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S46G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S46G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S46G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S46G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S46G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S46G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S46G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S46G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S46G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S46G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S46G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S46G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S46G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S46G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S46G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ownCap1011B0S46G0B0.c ⟨⟨false, 2356161138731627002⟩, ⟨false, 2356161138731627002⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905653800627⟩, ⟨false, 5651905653800627⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S46G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S46G0B0_fin

private theorem ownCap1011B0S46G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨17, 16⟩ ⟨213, 200⟩ ⟨23, 10⟩ ⟨97864402027, 100000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2356161138731627002⟩ ownCap1011B0S46G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S46G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S46G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S46G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip46_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip46 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip46_head ownCap1011B0Strip46_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S46G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S46G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip47_dbase :
    computeStripDBaseHi ownCap1011B0Strip47.rhoLo ownCap1011B0Strip47.rhoHi ownCap1011B0Strip47.R
      ownCap1011B0Strip47.bRhoHiHi ownCap1011B0Strip47.bRhoLoHi ownCap1011B0Strip47.sRhoLo = some ⟨false, 2358110648526607845⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip47_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip47 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S47G0_head :
    checkSupportHGroupHeader ⟨427, 400⟩ ownCap1011B0S47G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S47G0B0_bds :
    computeSubcellBounds ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ⟨488917475237, 500000000000⟩ ⟨false, 2358110648526607845⟩
      ⟨400, 427⟩ ⟨1, 1⟩ ownCap1011B0S47G0B0 =
      some (⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩, ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩, ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩, ⟨⟨false, 82289098702691537⟩, ⟨false, 82289098702691537⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S47G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c
      ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 82289098702691537⟩, ⟨false, 82289098702691537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S47G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2346244448844461⟩, ⟨false, 94376189743175823⟩), (⟨false, 2509402853578749⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S47G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c
      ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 82289098702691537⟩, ⟨false, 82289098702691537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S47G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 7112143383902314⟩, ⟨false, 34165297818867432⟩), (⟨false, 6927984876150373⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S47G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c
      ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 82289098702691537⟩, ⟨false, 82289098702691537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S47G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3400517438664643⟩, ⟨false, 4585195693079915⟩), (⟨false, 2763471457007923⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S47G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c
      ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S47G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 164029674148117⟩, ⟨false, 91125429340573⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S47G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c
      ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S47G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 559190454899321⟩, ⟨false, 368039747899484⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S47G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c
      ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S47G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨52349, 65536⟩, [⟨false, 1699457656473579⟩, ⟨false, 1361920695688272⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S47G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c
      ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S47G0B0.highPanels =
      [some ⟨⟨52349, 65536⟩, ⟨280833, 327680⟩, [⟨false, 3679489780978777⟩, ⟨false, 3288513383206344⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S47G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c
      ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S47G0B0.highPanels =
      [some ⟨⟨280833, 327680⟩, ⟨299921, 327680⟩, [⟨false, 4914084125139203⟩, ⟨false, 4704307930817913⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S47G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c
      ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S47G0B0.highPanels =
      [some ⟨⟨299921, 327680⟩, ⟨319009, 327680⟩, [⟨false, 3432673478830817⟩, ⟨false, 3403875128842827⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S47G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c
      ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S47G0B0.highPanels =
      [some ⟨⟨319009, 327680⟩, ⟨1023, 1024⟩, [⟨false, 403136127270621⟩, ⟨false, 403131629551600⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S47G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ⟨488917475237, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨400, 427⟩ ⟨1, 1⟩ ownCap1011B0S47G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2346244448844461⟩, ⟨false, 94376189743175823⟩), (⟨false, 2509402853578749⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 7112143383902314⟩, ⟨false, 34165297818867432⟩), (⟨false, 6927984876150373⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3400517438664643⟩, ⟨false, 4585195693079915⟩), (⟨false, 2763471457007923⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 164029674148117⟩, ⟨false, 91125429340573⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 559190454899321⟩, ⟨false, 368039747899484⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨52349, 65536⟩, [⟨false, 1699457656473579⟩, ⟨false, 1361920695688272⟩]⟩,
      some ⟨⟨52349, 65536⟩, ⟨280833, 327680⟩, [⟨false, 3679489780978777⟩, ⟨false, 3288513383206344⟩]⟩,
      some ⟨⟨280833, 327680⟩, ⟨299921, 327680⟩, [⟨false, 4914084125139203⟩, ⟨false, 4704307930817913⟩]⟩,
      some ⟨⟨299921, 327680⟩, ⟨319009, 327680⟩, [⟨false, 3432673478830817⟩, ⟨false, 3403875128842827⟩]⟩,
      some ⟨⟨319009, 327680⟩, ⟨1023, 1024⟩, [⟨false, 403136127270621⟩, ⟨false, 403131629551600⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S47G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ⟨488917475237, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2358110648526607845⟩ ⟨400, 427⟩ ⟨1, 1⟩ ownCap1011B0S47G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S47G0B0_bds ownCap1011B0Sl03_a0_eq ownCap1011B0Sl03_endN_eq ownCap1011B0Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 82289098702691537⟩, ⟨false, 82289098702691537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S47G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S47G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 82289098702691537⟩, ⟨false, 82289098702691537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S47G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S47G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 82289098702691537⟩, ⟨false, 82289098702691537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S47G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S47G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 82289098702691537⟩, ⟨false, 82289098702691537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S47G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S47G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S47G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S47G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S47G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S47G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S47G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S47G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S47G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S47G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S47G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S47G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S47G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S47G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S47G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ownCap1011B0S47G0B0.c ⟨⟨false, 2358110648526607845⟩, ⟨false, 2358110648526607845⟩⟩ ⟨⟨false, 1455594281392160563⟩, ⟨false, 1455594281392160563⟩⟩ ⟨⟨false, 5873336335772859⟩, ⟨false, 5873336335772859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S47G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S47G0B0_fin

private theorem ownCap1011B0S47G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨213, 200⟩ ⟨427, 400⟩ ⟨23, 10⟩ ⟨488917475237, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2358110648526607845⟩ ownCap1011B0S47G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S47G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S47G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S47G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip47_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip47 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip47_head ownCap1011B0Strip47_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S47G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S47G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip48_dbase :
    computeStripDBaseHi ownCap1011B0Strip48.rhoLo ownCap1011B0Strip48.rhoHi ownCap1011B0Strip48.R
      ownCap1011B0Strip48.bRhoHiHi ownCap1011B0Strip48.bRhoLoHi ownCap1011B0Strip48.sRhoLo = some ⟨false, 2360061201483813135⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip48_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip48 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S48G0_head :
    checkSupportHGroupHeader ⟨107, 100⟩ ownCap1011B0S48G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S48G0B0_bds :
    computeSubcellBounds ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ⟨977026785477, 1000000000000⟩ ⟨false, 2360061201483813135⟩
      ⟨100, 107⟩ ⟨1, 1⟩ ownCap1011B0S48G0B0 =
      some (⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩, ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩, ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩, ⟨⟨false, 83828013682173836⟩, ⟨false, 83828013682173836⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S48G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c
      ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 83828013682173836⟩, ⟨false, 83828013682173836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S48G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2387083112148915⟩, ⟨false, 94376189743175823⟩), (⟨false, 2553104255390341⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S48G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c
      ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 83828013682173836⟩, ⟨false, 83828013682173836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S48G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 7214668816330997⟩, ⟨false, 34165297818867432⟩), (⟨false, 7028242394375387⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S48G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c
      ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 83828013682173836⟩, ⟨false, 83828013682173836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S48G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3440125429060054⟩, ⟨false, 4585195693079915⟩), (⟨false, 2795794455101018⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S48G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c
      ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S48G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 165952941056829⟩, ⟨false, 92249591188712⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S48G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c
      ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S48G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 579411159039889⟩, ⟨false, 381392680861254⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S48G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c
      ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S48G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨52349, 65536⟩, [⟨false, 1732667764102290⟩, ⟨false, 1391082845102854⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S48G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c
      ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S48G0B0.highPanels =
      [some ⟨⟨52349, 65536⟩, ⟨280833, 327680⟩, [⟨false, 3726679047245043⟩, ⟨false, 3334774106736083⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S48G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c
      ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S48G0B0.highPanels =
      [some ⟨⟨280833, 327680⟩, ⟨299921, 327680⟩, [⟨false, 4951235687156280⟩, ⟨false, 4743328634888311⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S48G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c
      ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S48G0B0.highPanels =
      [some ⟨⟨299921, 327680⟩, ⟨319009, 327680⟩, [⟨false, 3443060023411002⟩, ⟨false, 3415178831778793⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S48G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c
      ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S48G0B0.highPanels =
      [some ⟨⟨319009, 327680⟩, ⟨1023, 1024⟩, [⟨false, 403157272200832⟩, ⟨false, 403154888201048⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S48G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ⟨977026785477, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨100, 107⟩ ⟨1, 1⟩ ownCap1011B0S48G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2387083112148915⟩, ⟨false, 94376189743175823⟩), (⟨false, 2553104255390341⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 7214668816330997⟩, ⟨false, 34165297818867432⟩), (⟨false, 7028242394375387⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3440125429060054⟩, ⟨false, 4585195693079915⟩), (⟨false, 2795794455101018⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 165952941056829⟩, ⟨false, 92249591188712⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨30183, 40960⟩, [⟨false, 579411159039889⟩, ⟨false, 381392680861254⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨52349, 65536⟩, [⟨false, 1732667764102290⟩, ⟨false, 1391082845102854⟩]⟩,
      some ⟨⟨52349, 65536⟩, ⟨280833, 327680⟩, [⟨false, 3726679047245043⟩, ⟨false, 3334774106736083⟩]⟩,
      some ⟨⟨280833, 327680⟩, ⟨299921, 327680⟩, [⟨false, 4951235687156280⟩, ⟨false, 4743328634888311⟩]⟩,
      some ⟨⟨299921, 327680⟩, ⟨319009, 327680⟩, [⟨false, 3443060023411002⟩, ⟨false, 3415178831778793⟩]⟩,
      some ⟨⟨319009, 327680⟩, ⟨1023, 1024⟩, [⟨false, 403157272200832⟩, ⟨false, 403154888201048⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S48G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ⟨977026785477, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2360061201483813135⟩ ⟨100, 107⟩ ⟨1, 1⟩ ownCap1011B0S48G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S48G0B0_bds ownCap1011B0Sl03_a0_eq ownCap1011B0Sl03_endN_eq ownCap1011B0Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 83828013682173836⟩, ⟨false, 83828013682173836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S48G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S48G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 83828013682173836⟩, ⟨false, 83828013682173836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S48G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S48G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 83828013682173836⟩, ⟨false, 83828013682173836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S48G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S48G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 83828013682173836⟩, ⟨false, 83828013682173836⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S48G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S48G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S48G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S48G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S48G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S48G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S48G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S48G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S48G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S48G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S48G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S48G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S48G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S48G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S48G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ownCap1011B0S48G0B0.c ⟨⟨false, 2360061201483813135⟩, ⟨false, 2360061201483813135⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068788134903⟩, ⟨false, 6095068788134903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S48G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S48G0B0_fin

private theorem ownCap1011B0S48G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨427, 400⟩ ⟨107, 100⟩ ⟨23, 10⟩ ⟨977026785477, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2360061201483813135⟩ ownCap1011B0S48G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S48G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S48G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S48G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip48_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip48 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip48_head ownCap1011B0Strip48_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S48G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S48G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip49_dbase :
    computeStripDBaseHi ownCap1011B0Strip49.rhoLo ownCap1011B0Strip49.rhoHi ownCap1011B0Strip49.R
      ownCap1011B0Strip49.bRhoHiHi ownCap1011B0Strip49.bRhoLoHi ownCap1011B0Strip49.sRhoLo = some ⟨false, 2363965433227830041⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip49_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip49 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S49G0_head :
    checkSupportHGroupHeader ⟨43, 40⟩ ownCap1011B0S49G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S49G0B0_bds :
    computeSubcellBounds ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ⟨243853291677, 250000000000⟩ ⟨false, 2363965433227830041⟩
      ⟨40, 43⟩ ⟨1, 1⟩ ownCap1011B0S49G0B0 =
      some (⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩, ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩, ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩, ⟨⟨false, 86830068133603684⟩, ⟨false, 86830068133603684⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S49G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c
      ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 86830068133603684⟩, ⟨false, 86830068133603684⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S49G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2467269073863022⟩, ⟨false, 94376189743175823⟩), (⟨false, 2638906098445641⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S49G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c
      ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 86830068133603684⟩, ⟨false, 86830068133603684⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S49G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 7419346880263882⟩, ⟨false, 34165297818867432⟩), (⟨false, 7228282071299553⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S49G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c
      ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 86830068133603684⟩, ⟨false, 86830068133603684⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S49G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3520790705145707⟩, ⟨false, 4585195693079915⟩), (⟨false, 2861537978763481⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S49G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c
      ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S49G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 169883450561761⟩, ⟨false, 94546180636536⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S49G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c
      ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S49G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨119539, 163840⟩, [⟨false, 506115911914310⟩, ⟨false, 333617545989659⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S49G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c
      ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S49G0B0.highPanels =
      [some ⟨⟨119539, 163840⟩, ⟨259359, 327680⟩, [⟨false, 1572508615481666⟩, ⟨false, 1246949755659473⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S49G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c
      ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S49G0B0.highPanels =
      [some ⟨⟨259359, 327680⟩, ⟨278447, 327680⟩, [⟨false, 3561436787135255⟩, ⟨false, 3159924419136878⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S49G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c
      ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S49G0B0.highPanels =
      [some ⟨⟨278447, 327680⟩, ⟨59507, 65536⟩, [⟨false, 5003206569707468⟩, ⟨false, 4768841599027121⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S49G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c
      ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S49G0B0.highPanels =
      [some ⟨⟨59507, 65536⟩, ⟨316623, 327680⟩, [⟨false, 3817843325698195⟩, ⟨false, 3779500156658317⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S49G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c
      ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S49G0B0.highPanels =
      [some ⟨⟨316623, 327680⟩, ⟨1023, 1024⟩, [⟨false, 655512199561817⟩, ⟨false, 655461598472243⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S49G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ⟨243853291677, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨40, 43⟩ ⟨1, 1⟩ ownCap1011B0S49G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2467269073863022⟩, ⟨false, 94376189743175823⟩), (⟨false, 2638906098445641⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 7419346880263882⟩, ⟨false, 34165297818867432⟩), (⟨false, 7228282071299553⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3520790705145707⟩, ⟨false, 4585195693079915⟩), (⟨false, 2861537978763481⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 169883450561761⟩, ⟨false, 94546180636536⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨119539, 163840⟩, [⟨false, 506115911914310⟩, ⟨false, 333617545989659⟩]⟩,
      some ⟨⟨119539, 163840⟩, ⟨259359, 327680⟩, [⟨false, 1572508615481666⟩, ⟨false, 1246949755659473⟩]⟩,
      some ⟨⟨259359, 327680⟩, ⟨278447, 327680⟩, [⟨false, 3561436787135255⟩, ⟨false, 3159924419136878⟩]⟩,
      some ⟨⟨278447, 327680⟩, ⟨59507, 65536⟩, [⟨false, 5003206569707468⟩, ⟨false, 4768841599027121⟩]⟩,
      some ⟨⟨59507, 65536⟩, ⟨316623, 327680⟩, [⟨false, 3817843325698195⟩, ⟨false, 3779500156658317⟩]⟩,
      some ⟨⟨316623, 327680⟩, ⟨1023, 1024⟩, [⟨false, 655512199561817⟩, ⟨false, 655461598472243⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S49G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ⟨243853291677, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2363965433227830041⟩ ⟨40, 43⟩ ⟨1, 1⟩ ownCap1011B0S49G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S49G0B0_bds ownCap1011B0Sl03_a0_eq ownCap1011B0Sl03_endN_eq ownCap1011B0Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 86830068133603684⟩, ⟨false, 86830068133603684⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S49G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S49G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 86830068133603684⟩, ⟨false, 86830068133603684⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S49G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S49G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 86830068133603684⟩, ⟨false, 86830068133603684⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S49G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S49G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 86830068133603684⟩, ⟨false, 86830068133603684⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S49G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S49G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S49G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S49G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S49G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S49G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S49G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S49G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S49G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S49G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S49G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S49G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S49G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S49G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S49G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ownCap1011B0S49G0B0.c ⟨⟨false, 2363965433227830041⟩, ⟨false, 2363965433227830041⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439764077658⟩, ⟨false, 6539439764077658⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S49G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S49G0B0_fin

private theorem ownCap1011B0S49G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ⟨243853291677, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2363965433227830041⟩ ownCap1011B0S49G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S49G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S49G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S49G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip49_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip49 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip49_head ownCap1011B0Strip49_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S49G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S49G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip50_dbase :
    computeStripDBaseHi ownCap1011B0Strip50.rhoLo ownCap1011B0Strip50.rhoHi ownCap1011B0Strip50.R
      ownCap1011B0Strip50.bRhoHiHi ownCap1011B0Strip50.bRhoLoHi ownCap1011B0Strip50.sRhoLo = some ⟨false, 2367873826642626168⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip50_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip50 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S50G0_head :
    checkSupportHGroupHeader ⟨27, 25⟩ ownCap1011B0S50G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S50G0B0_bds :
    computeSubcellBounds ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ⟨973803157613, 1000000000000⟩ ⟨false, 2367873826642626168⟩
      ⟨25, 27⟩ ⟨1, 1⟩ ownCap1011B0S50G0B0 =
      some (⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩, ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩, ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩, ⟨⟨false, 89739511265243449⟩, ⟨false, 89739511265243449⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S50G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c
      ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 89739511265243449⟩, ⟨false, 89739511265243449⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S50G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2544776003045494⟩, ⟨false, 94376189743175823⟩), (⟨false, 2721844261521600⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S50G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c
      ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 89739511265243449⟩, ⟨false, 89739511265243449⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S50G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 7615800515208723⟩, ⟨false, 34165297818867432⟩), (⟨false, 7420363459228404⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S50G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c
      ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 89739511265243449⟩, ⟨false, 89739511265243449⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S50G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3597648294763927⟩, ⟨false, 4585195693079915⟩), (⟨false, 2924294281726991⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S50G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c
      ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S50G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 173926679220049⟩, ⟨false, 96908570836841⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S50G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c
      ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S50G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨119539, 163840⟩, [⟨false, 517306374358391⟩, ⟨false, 338240849609976⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S50G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c
      ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S50G0B0.highPanels =
      [some ⟨⟨119539, 163840⟩, ⟨259359, 327680⟩, [⟨false, 1636048459495898⟩, ⟨false, 1302209138944208⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S50G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c
      ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S50G0B0.highPanels =
      [some ⟨⟨259359, 327680⟩, ⟨278447, 327680⟩, [⟨false, 3656095262915688⟩, ⟨false, 3252103761810373⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S50G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c
      ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S50G0B0.highPanels =
      [some ⟨⟨278447, 327680⟩, ⟨59507, 65536⟩, [⟨false, 5082514065496988⟩, ⟨false, 4851808250947734⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S50G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c
      ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S50G0B0.highPanels =
      [some ⟨⟨59507, 65536⟩, ⟨316623, 327680⟩, [⟨false, 3843213172934035⟩, ⟨false, 3807066350612886⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S50G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c
      ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S50G0B0.highPanels =
      [some ⟨⟨316623, 327680⟩, ⟨1023, 1024⟩, [⟨false, 655724941051010⟩, ⟨false, 655695569586490⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S50G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ⟨973803157613, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨25, 27⟩ ⟨1, 1⟩ ownCap1011B0S50G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2544776003045494⟩, ⟨false, 94376189743175823⟩), (⟨false, 2721844261521600⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 7615800515208723⟩, ⟨false, 34165297818867432⟩), (⟨false, 7420363459228404⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3597648294763927⟩, ⟨false, 4585195693079915⟩), (⟨false, 2924294281726991⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 173926679220049⟩, ⟨false, 96908570836841⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨119539, 163840⟩, [⟨false, 517306374358391⟩, ⟨false, 338240849609976⟩]⟩,
      some ⟨⟨119539, 163840⟩, ⟨259359, 327680⟩, [⟨false, 1636048459495898⟩, ⟨false, 1302209138944208⟩]⟩,
      some ⟨⟨259359, 327680⟩, ⟨278447, 327680⟩, [⟨false, 3656095262915688⟩, ⟨false, 3252103761810373⟩]⟩,
      some ⟨⟨278447, 327680⟩, ⟨59507, 65536⟩, [⟨false, 5082514065496988⟩, ⟨false, 4851808250947734⟩]⟩,
      some ⟨⟨59507, 65536⟩, ⟨316623, 327680⟩, [⟨false, 3843213172934035⟩, ⟨false, 3807066350612886⟩]⟩,
      some ⟨⟨316623, 327680⟩, ⟨1023, 1024⟩, [⟨false, 655724941051010⟩, ⟨false, 655695569586490⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S50G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ⟨973803157613, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2367873826642626168⟩ ⟨25, 27⟩ ⟨1, 1⟩ ownCap1011B0S50G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S50G0B0_bds ownCap1011B0Sl03_a0_eq ownCap1011B0Sl03_endN_eq ownCap1011B0Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 89739511265243449⟩, ⟨false, 89739511265243449⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S50G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S50G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 89739511265243449⟩, ⟨false, 89739511265243449⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S50G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S50G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 89739511265243449⟩, ⟨false, 89739511265243449⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S50G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S50G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 89739511265243449⟩, ⟨false, 89739511265243449⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S50G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S50G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S50G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S50G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S50G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S50G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S50G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S50G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S50G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S50G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S50G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S50G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S50G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S50G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S50G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ownCap1011B0S50G0B0.c ⟨⟨false, 2367873826642626168⟩, ⟨false, 2367873826642626168⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020098892975⟩, ⟨false, 6985020098892975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S50G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S50G0B0_fin

private theorem ownCap1011B0S50G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ⟨973803157613, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2367873826642626168⟩ ownCap1011B0S50G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S50G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S50G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S50G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip50_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip50 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip50_head ownCap1011B0Strip50_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S50G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S50G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip51_dbase :
    computeStripDBaseHi ownCap1011B0Strip51.rhoLo ownCap1011B0Strip51.rhoHi ownCap1011B0Strip51.R
      ownCap1011B0Strip51.bRhoHiHi ownCap1011B0Strip51.bRhoLoHi ownCap1011B0Strip51.sRhoLo = some ⟨false, 2371786374391009059⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip51_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip51 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S51G0_head :
    checkSupportHGroupHeader ⟨217, 200⟩ ownCap1011B0S51G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S51G0B0_bds :
    computeSubcellBounds ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ⟨243049187957, 250000000000⟩ ⟨false, 2371786374391009059⟩
      ⟨200, 217⟩ ⟨1, 1⟩ ownCap1011B0S51G0B0 =
      some (⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩, ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩, ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩, ⟨⟨false, 92565085601407325⟩, ⟨false, 92565085601407325⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S51G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c
      ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 92565085601407325⟩, ⟨false, 92565085601407325⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S51G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2620195650494524⟩, ⟨false, 94376189743175823⟩), (⟨false, 2802547978144873⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S51G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c
      ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 92565085601407325⟩, ⟨false, 92565085601407325⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S51G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 7807922617324941⟩, ⟨false, 34165297818867432⟩), (⟨false, 7608196951362028⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S51G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c
      ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 92565085601407325⟩, ⟨false, 92565085601407325⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S51G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3673465385117833⟩, ⟨false, 4585195693079915⟩), (⟨false, 2986200587200200⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S51G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c
      ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S51G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 178080690974871⟩, ⟨false, 99336144749696⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S51G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c
      ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S51G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨119539, 163840⟩, [⟨false, 558202750598934⟩, ⟨false, 365730219562015⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S51G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c
      ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S51G0B0.highPanels =
      [some ⟨⟨119539, 163840⟩, ⟨259359, 327680⟩, [⟨false, 1701219998600754⟩, ⟨false, 1359101918359730⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S51G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c
      ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S51G0B0.highPanels =
      [some ⟨⟨259359, 327680⟩, ⟨278447, 327680⟩, [⟨false, 3751798529162829⟩, ⟨false, 3345536724307484⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S51G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c
      ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S51G0B0.highPanels =
      [some ⟨⟨278447, 327680⟩, ⟨59507, 65536⟩, [⟨false, 5161474813405675⟩, ⟨false, 4934537631044499⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S51G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c
      ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S51G0B0.highPanels =
      [some ⟨⟨59507, 65536⟩, ⟨316623, 327680⟩, [⟨false, 3867716230780442⟩, ⟨false, 3833707821838453⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S51G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c
      ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S51G0B0.highPanels =
      [some ⟨⟨316623, 327680⟩, ⟨1023, 1024⟩, [⟨false, 655878803632599⟩, ⟨false, 655864776036077⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S51G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ⟨243049187957, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨200, 217⟩ ⟨1, 1⟩ ownCap1011B0S51G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2620195650494524⟩, ⟨false, 94376189743175823⟩), (⟨false, 2802547978144873⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 7807922617324941⟩, ⟨false, 34165297818867432⟩), (⟨false, 7608196951362028⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3673465385117833⟩, ⟨false, 4585195693079915⟩), (⟨false, 2986200587200200⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 178080690974871⟩, ⟨false, 99336144749696⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨119539, 163840⟩, [⟨false, 558202750598934⟩, ⟨false, 365730219562015⟩]⟩,
      some ⟨⟨119539, 163840⟩, ⟨259359, 327680⟩, [⟨false, 1701219998600754⟩, ⟨false, 1359101918359730⟩]⟩,
      some ⟨⟨259359, 327680⟩, ⟨278447, 327680⟩, [⟨false, 3751798529162829⟩, ⟨false, 3345536724307484⟩]⟩,
      some ⟨⟨278447, 327680⟩, ⟨59507, 65536⟩, [⟨false, 5161474813405675⟩, ⟨false, 4934537631044499⟩]⟩,
      some ⟨⟨59507, 65536⟩, ⟨316623, 327680⟩, [⟨false, 3867716230780442⟩, ⟨false, 3833707821838453⟩]⟩,
      some ⟨⟨316623, 327680⟩, ⟨1023, 1024⟩, [⟨false, 655878803632599⟩, ⟨false, 655864776036077⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S51G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ⟨243049187957, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2371786374391009059⟩ ⟨200, 217⟩ ⟨1, 1⟩ ownCap1011B0S51G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S51G0B0_bds ownCap1011B0Sl03_a0_eq ownCap1011B0Sl03_endN_eq ownCap1011B0Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 92565085601407325⟩, ⟨false, 92565085601407325⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S51G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S51G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 92565085601407325⟩, ⟨false, 92565085601407325⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S51G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S51G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 92565085601407325⟩, ⟨false, 92565085601407325⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S51G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S51G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 92565085601407325⟩, ⟨false, 92565085601407325⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S51G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S51G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S51G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S51G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S51G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S51G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S51G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S51G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S51G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S51G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S51G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S51G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S51G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S51G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S51G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ownCap1011B0S51G0B0.c ⟨⟨false, 2371786374391009059⟩, ⟨false, 2371786374391009059⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811305590752⟩, ⟨false, 7431811305590752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S51G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S51G0B0_fin

private theorem ownCap1011B0S51G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ⟨243049187957, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2371786374391009059⟩ ownCap1011B0S51G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S51G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S51G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S51G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip51_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip51 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip51_head ownCap1011B0Strip51_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S51G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S51G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip52_dbase :
    computeStripDBaseHi ownCap1011B0Strip52.rhoLo ownCap1011B0Strip52.rhoHi ownCap1011B0Strip52.R
      ownCap1011B0Strip52.bRhoHiHi ownCap1011B0Strip52.bRhoLoHi ownCap1011B0Strip52.sRhoLo = some ⟨false, 2375703069125409967⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip52_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip52 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S52G0_head :
    checkSupportHGroupHeader ⟨109, 100⟩ ownCap1011B0S52G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S52G0B0_bds :
    computeSubcellBounds ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ⟨48529697149, 50000000000⟩ ⟨false, 2375703069125409967⟩
      ⟨100, 109⟩ ⟨1, 1⟩ ownCap1011B0S52G0B0 =
      some (⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩, ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩, ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩, ⟨⟨false, 95314259384557649⟩, ⟨false, 95314259384557649⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S52G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c
      ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 95314259384557649⟩, ⟨false, 95314259384557649⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S52G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2693703978889183⟩, ⟨false, 94376189743175823⟩), (⟨false, 2881205700047293⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S52G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c
      ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 95314259384557649⟩, ⟨false, 95314259384557649⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S52G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 7996031072491694⟩, ⟨false, 34165297818867432⟩), (⟨false, 7792095271362379⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S52G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c
      ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 95314259384557649⟩, ⟨false, 95314259384557649⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S52G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3748326677404608⟩, ⟨false, 4585195693079915⟩), (⟨false, 3047322468540946⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S52G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c
      ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S52G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 182360451001395⟩, ⟨false, 101835741336124⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S52G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c
      ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S52G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨119539, 163840⟩, [⟨false, 607794480028332⟩, ⟨false, 399693123203049⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S52G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c
      ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S52G0B0.highPanels =
      [some ⟨⟨119539, 163840⟩, ⟨259359, 327680⟩, [⟨false, 1768031671017128⟩, ⟨false, 1417644065561735⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S52G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c
      ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S52G0B0.highPanels =
      [some ⟨⟨259359, 327680⟩, ⟨278447, 327680⟩, [⟨false, 3848517254278028⟩, ⟨false, 3440196417100198⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S52G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c
      ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S52G0B0.highPanels =
      [some ⟨⟨278447, 327680⟩, ⟨59507, 65536⟩, [⟨false, 5240050122068885⟩, ⟨false, 5016985752294860⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S52G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c
      ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S52G0B0.highPanels =
      [some ⟨⟨59507, 65536⟩, ⟨316623, 327680⟩, [⟨false, 3891341907512965⟩, ⟨false, 3859411191009977⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S52G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c
      ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S52G0B0.highPanels =
      [some ⟨⟨316623, 327680⟩, ⟨1023, 1024⟩, [⟨false, 655959412816853⟩, ⟨false, 655953439519304⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S52G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ⟨48529697149, 50000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨100, 109⟩ ⟨1, 1⟩ ownCap1011B0S52G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2693703978889183⟩, ⟨false, 94376189743175823⟩), (⟨false, 2881205700047293⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 7996031072491694⟩, ⟨false, 34165297818867432⟩), (⟨false, 7792095271362379⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3748326677404608⟩, ⟨false, 4585195693079915⟩), (⟨false, 3047322468540946⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 182360451001395⟩, ⟨false, 101835741336124⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨119539, 163840⟩, [⟨false, 607794480028332⟩, ⟨false, 399693123203049⟩]⟩,
      some ⟨⟨119539, 163840⟩, ⟨259359, 327680⟩, [⟨false, 1768031671017128⟩, ⟨false, 1417644065561735⟩]⟩,
      some ⟨⟨259359, 327680⟩, ⟨278447, 327680⟩, [⟨false, 3848517254278028⟩, ⟨false, 3440196417100198⟩]⟩,
      some ⟨⟨278447, 327680⟩, ⟨59507, 65536⟩, [⟨false, 5240050122068885⟩, ⟨false, 5016985752294860⟩]⟩,
      some ⟨⟨59507, 65536⟩, ⟨316623, 327680⟩, [⟨false, 3891341907512965⟩, ⟨false, 3859411191009977⟩]⟩,
      some ⟨⟨316623, 327680⟩, ⟨1023, 1024⟩, [⟨false, 655959412816853⟩, ⟨false, 655953439519304⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S52G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ⟨48529697149, 50000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2375703069125409967⟩ ⟨100, 109⟩ ⟨1, 1⟩ ownCap1011B0S52G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S52G0B0_bds ownCap1011B0Sl03_a0_eq ownCap1011B0Sl03_endN_eq ownCap1011B0Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 95314259384557649⟩, ⟨false, 95314259384557649⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S52G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S52G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 95314259384557649⟩, ⟨false, 95314259384557649⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S52G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S52G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 95314259384557649⟩, ⟨false, 95314259384557649⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S52G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S52G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 95314259384557649⟩, ⟨false, 95314259384557649⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S52G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S52G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S52G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S52G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S52G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S52G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S52G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S52G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S52G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S52G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S52G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S52G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S52G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S52G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S52G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ownCap1011B0S52G0B0.c ⟨⟨false, 2375703069125409967⟩, ⟨false, 2375703069125409967⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814892623335⟩, ⟨false, 7879814892623335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S52G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S52G0B0_fin

private theorem ownCap1011B0S52G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ⟨48529697149, 50000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2375703069125409967⟩ ownCap1011B0S52G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S52G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S52G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S52G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip52_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip52 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip52_head ownCap1011B0Strip52_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S52G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S52G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip53_dbase :
    computeStripDBaseHi ownCap1011B0Strip53.rhoLo ownCap1011B0Strip53.rhoHi ownCap1011B0Strip53.R
      ownCap1011B0Strip53.bRhoHiHi ownCap1011B0Strip53.bRhoLoHi ownCap1011B0Strip53.sRhoLo = some ⟨false, 2379623903485578006⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip53_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip53 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S53G0_head :
    checkSupportHGroupHeader ⟨219, 200⟩ ownCap1011B0S53G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S53G0B0_bds :
    computeSubcellBounds ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ⟨193798944937, 200000000000⟩ ⟨false, 2379623903485578006⟩
      ⟨200, 219⟩ ⟨1, 1⟩ ownCap1011B0S53G0B0 =
      some (⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩, ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩, ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩, ⟨⟨false, 97993471849122386⟩, ⟨false, 97993471849122386⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S53G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c
      ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 97993471849122386⟩, ⟨false, 97993471849122386⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S53G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2765453964709114⟩, ⟨false, 94376189743175823⟩), (⟨false, 2957981251492711⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S53G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c
      ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 97993471849122386⟩, ⟨false, 97993471849122386⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S53G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 8180407648232242⟩, ⟨false, 34165297818867432⟩), (⟨false, 7972335632051381⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S53G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c
      ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 97993471849122386⟩, ⟨false, 97993471849122386⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S53G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3822294874880416⟩, ⟨false, 4585195693079915⟩), (⟨false, 3107711763398771⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S53G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c
      ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S53G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 186772982005806⟩, ⟨false, 104411074331518⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S53G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c
      ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S53G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨119539, 163840⟩, [⟨false, 627665363413217⟩, ⟨false, 412885908931702⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S53G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c
      ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S53G0B0.highPanels =
      [some ⟨⟨119539, 163840⟩, ⟨129083, 163840⟩, [⟨false, 1665941267935923⟩, ⟨false, 1333515748151927⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S53G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c
      ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S53G0B0.highPanels =
      [some ⟨⟨129083, 163840⟩, ⟨138627, 163840⟩, [⟨false, 3809181294559852⟩, ⟨false, 3394826520402798⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S53G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c
      ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S53G0B0.highPanels =
      [some ⟨⟨138627, 163840⟩, ⟨148171, 163840⟩, [⟨false, 5301259844586579⟩, ⟨false, 5066516369663725⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S53G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c
      ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S53G0B0.highPanels =
      [some ⟨⟨148171, 163840⟩, ⟨31543, 32768⟩, [⟨false, 4089388459960165⟩, ⟨false, 4053116587480202⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S53G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c
      ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S53G0B0.highPanels =
      [some ⟨⟨31543, 32768⟩, ⟨1023, 1024⟩, [⟨false, 805213974931766⟩, ⟨false, 805195247019607⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S53G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ⟨193798944937, 200000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨200, 219⟩ ⟨1, 1⟩ ownCap1011B0S53G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2765453964709114⟩, ⟨false, 94376189743175823⟩), (⟨false, 2957981251492711⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 8180407648232242⟩, ⟨false, 34165297818867432⟩), (⟨false, 7972335632051381⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3822294874880416⟩, ⟨false, 4585195693079915⟩), (⟨false, 3107711763398771⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 186772982005806⟩, ⟨false, 104411074331518⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨119539, 163840⟩, [⟨false, 627665363413217⟩, ⟨false, 412885908931702⟩]⟩,
      some ⟨⟨119539, 163840⟩, ⟨129083, 163840⟩, [⟨false, 1665941267935923⟩, ⟨false, 1333515748151927⟩]⟩,
      some ⟨⟨129083, 163840⟩, ⟨138627, 163840⟩, [⟨false, 3809181294559852⟩, ⟨false, 3394826520402798⟩]⟩,
      some ⟨⟨138627, 163840⟩, ⟨148171, 163840⟩, [⟨false, 5301259844586579⟩, ⟨false, 5066516369663725⟩]⟩,
      some ⟨⟨148171, 163840⟩, ⟨31543, 32768⟩, [⟨false, 4089388459960165⟩, ⟨false, 4053116587480202⟩]⟩,
      some ⟨⟨31543, 32768⟩, ⟨1023, 1024⟩, [⟨false, 805213974931766⟩, ⟨false, 805195247019607⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S53G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ⟨193798944937, 200000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2379623903485578006⟩ ⟨200, 219⟩ ⟨1, 1⟩ ownCap1011B0S53G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S53G0B0_bds ownCap1011B0Sl03_a0_eq ownCap1011B0Sl03_endN_eq ownCap1011B0Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 97993471849122386⟩, ⟨false, 97993471849122386⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S53G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S53G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 97993471849122386⟩, ⟨false, 97993471849122386⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S53G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S53G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 97993471849122386⟩, ⟨false, 97993471849122386⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S53G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S53G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 97993471849122386⟩, ⟨false, 97993471849122386⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S53G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S53G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S53G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S53G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S53G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S53G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S53G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S53G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S53G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S53G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S53G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S53G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S53G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S53G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S53G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ownCap1011B0S53G0B0.c ⟨⟨false, 2379623903485578006⟩, ⟨false, 2379623903485578006⟩⟩ ⟨⟨false, 1578905412675066099⟩, ⟨false, 1578905412675066099⟩⟩ ⟨⟨false, 8329032364019722⟩, ⟨false, 8329032364019722⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S53G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S53G0B0_fin

private theorem ownCap1011B0S53G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨109, 100⟩ ⟨219, 200⟩ ⟨23, 10⟩ ⟨193798944937, 200000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2379623903485578006⟩ ownCap1011B0S53G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S53G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S53G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S53G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip53_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip53 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip53_head ownCap1011B0Strip53_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S53G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S53G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip54_dbase :
    computeStripDBaseHi ownCap1011B0Strip54.rhoLo ownCap1011B0Strip54.rhoHi ownCap1011B0Strip54.R
      ownCap1011B0Strip54.bRhoHiHi ownCap1011B0Strip54.bRhoLoHi ownCap1011B0Strip54.sRhoLo = some ⟨false, 2383548870099733074⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip54_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip54 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S54G0_head :
    checkSupportHGroupHeader ⟨11, 10⟩ ownCap1011B0S54G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S54G0B0_bds :
    computeSubcellBounds ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ⟨967399090549, 1000000000000⟩ ⟨false, 2383548870099733074⟩
      ⟨10, 11⟩ ⟨1, 1⟩ ownCap1011B0S54G0B0 =
      some (⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩, ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩, ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩, ⟨⟨false, 100608320979511804⟩, ⟨false, 100608320979511804⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S54G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c
      ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 100608320979511804⟩, ⟨false, 100608320979511804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S54G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2835579587567187⟩, ⟨false, 94376189743175823⟩), (⟨false, 3033018105084955⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S54G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c
      ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 100608320979511804⟩, ⟨false, 100608320979511804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S54G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 8361303635258895⟩, ⟨false, 34165297818867432⟩), (⟨false, 8149165060700231⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S54G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c
      ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 100608320979511804⟩, ⟨false, 100608320979511804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S54G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3895427279549432⟩, ⟨false, 4585195693079915⟩), (⟨false, 3167415839865713⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S54G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c
      ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S54G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 191326015898715⟩, ⟨false, 107066244512765⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S54G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c
      ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S54G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨119539, 163840⟩, [⟨false, 647657450381154⟩, ⟨false, 432310673583915⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S54G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c
      ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S54G0B0.highPanels =
      [some ⟨⟨119539, 163840⟩, ⟨129083, 163840⟩, [⟨false, 1730566359552104⟩, ⟨false, 1390283668775851⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S54G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c
      ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S54G0B0.highPanels =
      [some ⟨⟨129083, 163840⟩, ⟨138627, 163840⟩, [⟨false, 3907136701606139⟩, ⟨false, 3490643973595718⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S54G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c
      ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S54G0B0.highPanels =
      [some ⟨⟨138627, 163840⟩, ⟨148171, 163840⟩, [⟨false, 5381898104449993⟩, ⟨false, 5151101254926704⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S54G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c
      ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S54G0B0.highPanels =
      [some ⟨⟨148171, 163840⟩, ⟨31543, 32768⟩, [⟨false, 4114373024013656⟩, ⟨false, 4080295468457143⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S54G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c
      ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S54G0B0.highPanels =
      [some ⟨⟨31543, 32768⟩, ⟨1023, 1024⟩, [⟨false, 805313710360096⟩, ⟨false, 805304945885142⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S54G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ⟨967399090549, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨10, 11⟩ ⟨1, 1⟩ ownCap1011B0S54G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 2835579587567187⟩, ⟨false, 94376189743175823⟩), (⟨false, 3033018105084955⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 8361303635258895⟩, ⟨false, 34165297818867432⟩), (⟨false, 8149165060700231⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 3895427279549432⟩, ⟨false, 4585195693079915⟩), (⟨false, 3167415839865713⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 191326015898715⟩, ⟨false, 107066244512765⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨119539, 163840⟩, [⟨false, 647657450381154⟩, ⟨false, 432310673583915⟩]⟩,
      some ⟨⟨119539, 163840⟩, ⟨129083, 163840⟩, [⟨false, 1730566359552104⟩, ⟨false, 1390283668775851⟩]⟩,
      some ⟨⟨129083, 163840⟩, ⟨138627, 163840⟩, [⟨false, 3907136701606139⟩, ⟨false, 3490643973595718⟩]⟩,
      some ⟨⟨138627, 163840⟩, ⟨148171, 163840⟩, [⟨false, 5381898104449993⟩, ⟨false, 5151101254926704⟩]⟩,
      some ⟨⟨148171, 163840⟩, ⟨31543, 32768⟩, [⟨false, 4114373024013656⟩, ⟨false, 4080295468457143⟩]⟩,
      some ⟨⟨31543, 32768⟩, ⟨1023, 1024⟩, [⟨false, 805313710360096⟩, ⟨false, 805304945885142⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S54G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ⟨967399090549, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2383548870099733074⟩ ⟨10, 11⟩ ⟨1, 1⟩ ownCap1011B0S54G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S54G0B0_bds ownCap1011B0Sl03_a0_eq ownCap1011B0Sl03_endN_eq ownCap1011B0Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 100608320979511804⟩, ⟨false, 100608320979511804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S54G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S54G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 100608320979511804⟩, ⟨false, 100608320979511804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S54G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S54G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 100608320979511804⟩, ⟨false, 100608320979511804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S54G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S54G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 100608320979511804⟩, ⟨false, 100608320979511804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S54G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S54G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S54G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S54G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S54G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S54G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S54G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S54G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S54G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S54G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S54G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S54G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S54G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S54G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S54G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ownCap1011B0S54G0B0.c ⟨⟨false, 2383548870099733074⟩, ⟨false, 2383548870099733074⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465219332645⟩, ⟨false, 8779465219332645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S54G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S54G0B0_fin

private theorem ownCap1011B0S54G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨219, 200⟩ ⟨11, 10⟩ ⟨23, 10⟩ ⟨967399090549, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2383548870099733074⟩ ownCap1011B0S54G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S54G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S54G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S54G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip54_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip54 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip54_head ownCap1011B0Strip54_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S54G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S54G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen
