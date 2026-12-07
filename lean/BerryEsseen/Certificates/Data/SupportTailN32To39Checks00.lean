module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN32To39Data

/-!
# Bounded-Support Prawitz Upper-Tail Cover `32 ≤ n ≤ 39` on `[19/10, 83/10]` (`R = 2r + 5/2`) — Kernel Verification (Slice 00)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN32To39Sl00_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Sl00_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Sl00_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip00_dbase :
    computeStripDBaseHi supTailN32To39Strip00.rhoLo supTailN32To39Strip00.rhoHi supTailN32To39Strip00.R
      supTailN32To39Strip00.bRhoHiHi supTailN32To39Strip00.bRhoLoHi supTailN32To39Strip00.sRhoLo = some ⟨false, 3756459173398988419⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip00_head :
    checkSupportStripHeader [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip00 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S00G0_head :
    checkSupportHGroupHeader ⟨21, 10⟩ supTailN32To39S00G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S00G0B0_bds :
    computeSubcellBounds ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ ⟨142278299, 200000000⟩ ⟨false, 3756459173398988419⟩
      ⟨47619, 100000⟩ ⟨147619, 200000⟩ supTailN32To39S00G0B0 =
      some (⟨⟨false, 3272100757617169369⟩, ⟨false, 3272100757617169369⟩⟩, ⟨⟨false, 10569252418523015211⟩, ⟨false, 10569252418523015211⟩⟩, ⟨⟨false, 125025438569087655⟩, ⟨false, 125025438569087655⟩⟩, ⟨⟨false, 379663689005418922⟩, ⟨false, 379663689005418922⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S00G0B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G0B0.c
      ⟨⟨false, 3272100757617169369⟩, ⟨false, 3272100757617169369⟩⟩ ⟨⟨false, 10569252418523015211⟩, ⟨false, 10569252418523015211⟩⟩ ⟨⟨false, 125025438569087655⟩, ⟨false, 125025438569087655⟩⟩ ⟨⟨false, 379663689005418922⟩, ⟨false, 379663689005418922⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨23, 100⟩, [(⟨false, 32630035965813409⟩, ⟨false, 107846839397254149⟩), (⟨false, 32369230042954593⟩, ⟨false, 106350986205059219⟩), (⟨false, 32110161016833939⟩, ⟨false, 104913589083511621⟩), (⟨false, 31854046337483465⟩, ⟨false, 103531241839060107⟩), (⟨false, 31601986845038537⟩, ⟨false, 102200784499264841⟩), (⟨false, 31354591932069246⟩, ⟨false, 100919368804822877⟩), (⟨false, 31112513489558700⟩, ⟨false, 99684221559174982⟩), (⟨false, 30876283207572458⟩, ⟨false, 98492796949262075⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S00G0B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G0B0.c
      ⟨⟨false, 3272100757617169369⟩, ⟨false, 3272100757617169369⟩⟩ ⟨⟨false, 10569252418523015211⟩, ⟨false, 10569252418523015211⟩⟩ ⟨⟨false, 125025438569087655⟩, ⟨false, 125025438569087655⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S00G0B0.highPanels =
      [some ⟨⟨23, 100⟩, ⟨5701, 7168⟩, [⟨false, 5190845246622907⟩, ⟨false, 4803925524508812⟩, ⟨false, 4454299029211036⟩, ⟨false, 4137383732609122⟩, ⟨false, 3849255598106402⟩, ⟨false, 3586544948947651⟩, ⟨false, 3346350310262386⟩, ⟨false, 3126166588639334⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S00G0B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G0B0.c
      ⟨⟨false, 3272100757617169369⟩, ⟨false, 3272100757617169369⟩⟩ ⟨⟨false, 10569252418523015211⟩, ⟨false, 10569252418523015211⟩⟩ ⟨⟨false, 125025438569087655⟩, ⟨false, 125025438569087655⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S00G0B0.highPanels =
      [some ⟨⟨5701, 7168⟩, ⟨1023, 1024⟩, [⟨false, 7359376080663765⟩, ⟨false, 7195609188026119⟩, ⟨false, 7040882525000084⟩, ⟨false, 6894659790276156⟩, ⟨false, 6756442016245221⟩, ⟨false, 6625764787162357⟩, ⟨false, 6502195673008298⟩, ⟨false, 6385331861944473⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ ⟨142278299, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨47619, 100000⟩ ⟨147619, 200000⟩ supTailN32To39S00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨23, 100⟩, [(⟨false, 32630035965813409⟩, ⟨false, 107846839397254149⟩), (⟨false, 32369230042954593⟩, ⟨false, 106350986205059219⟩), (⟨false, 32110161016833939⟩, ⟨false, 104913589083511621⟩), (⟨false, 31854046337483465⟩, ⟨false, 103531241839060107⟩), (⟨false, 31601986845038537⟩, ⟨false, 102200784499264841⟩), (⟨false, 31354591932069246⟩, ⟨false, 100919368804822877⟩), (⟨false, 31112513489558700⟩, ⟨false, 99684221559174982⟩), (⟨false, 30876283207572458⟩, ⟨false, 98492796949262075⟩)]⟩]
      [some ⟨⟨23, 100⟩, ⟨5701, 7168⟩, [⟨false, 5190845246622907⟩, ⟨false, 4803925524508812⟩, ⟨false, 4454299029211036⟩, ⟨false, 4137383732609122⟩, ⟨false, 3849255598106402⟩, ⟨false, 3586544948947651⟩, ⟨false, 3346350310262386⟩, ⟨false, 3126166588639334⟩]⟩,
      some ⟨⟨5701, 7168⟩, ⟨1023, 1024⟩, [⟨false, 7359376080663765⟩, ⟨false, 7195609188026119⟩, ⟨false, 7040882525000084⟩, ⟨false, 6894659790276156⟩, ⟨false, 6756442016245221⟩, ⟨false, 6625764787162357⟩, ⟨false, 6502195673008298⟩, ⟨false, 6385331861944473⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S00G0B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ ⟨142278299, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3756459173398988419⟩ ⟨47619, 100000⟩ ⟨147619, 200000⟩ supTailN32To39S00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S00G0B0_bds supTailN32To39Sl00_a0_eq supTailN32To39Sl00_endN_eq supTailN32To39Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G0B0.c ⟨⟨false, 3272100757617169369⟩, ⟨false, 3272100757617169369⟩⟩ ⟨⟨false, 10569252418523015211⟩, ⟨false, 10569252418523015211⟩⟩ ⟨⟨false, 125025438569087655⟩, ⟨false, 125025438569087655⟩⟩ ⟨⟨false, 379663689005418922⟩, ⟨false, 379663689005418922⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S00G0B0.lowPanels)) (congrArg₂ List.append supTailN32To39S00G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G0B0.c ⟨⟨false, 3272100757617169369⟩, ⟨false, 3272100757617169369⟩⟩ ⟨⟨false, 10569252418523015211⟩, ⟨false, 10569252418523015211⟩⟩ ⟨⟨false, 125025438569087655⟩, ⟨false, 125025438569087655⟩⟩ ⟨⟨false, 379663689005418922⟩, ⟨false, 379663689005418922⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN32To39S00G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G0B0.c ⟨⟨false, 3272100757617169369⟩, ⟨false, 3272100757617169369⟩⟩ ⟨⟨false, 10569252418523015211⟩, ⟨false, 10569252418523015211⟩⟩ ⟨⟨false, 125025438569087655⟩, ⟨false, 125025438569087655⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S00G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G0B0.c ⟨⟨false, 3272100757617169369⟩, ⟨false, 3272100757617169369⟩⟩ ⟨⟨false, 10569252418523015211⟩, ⟨false, 10569252418523015211⟩⟩ ⟨⟨false, 125025438569087655⟩, ⟨false, 125025438569087655⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S00G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S00G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G0B0.c ⟨⟨false, 3272100757617169369⟩, ⟨false, 3272100757617169369⟩⟩ ⟨⟨false, 10569252418523015211⟩, ⟨false, 10569252418523015211⟩⟩ ⟨⟨false, 125025438569087655⟩, ⟨false, 125025438569087655⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S00G0B0.highPanels))) = []))))))
    supTailN32To39S00G0B0_fin

private theorem supTailN32To39S00G0_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ ⟨142278299, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3756459173398988419⟩ supTailN32To39S00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S00G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S00G0B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN32To39S00G1_head :
    checkSupportHGroupHeader ⟨21, 10⟩ supTailN32To39S00G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S00G1B0_bds :
    computeSubcellBounds ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ ⟨142278299, 200000000⟩ ⟨false, 3756459173398988419⟩
      ⟨147619, 200000⟩ ⟨347619, 400000⟩ supTailN32To39S00G1B0 =
      some (⟨⟨false, 3423078710949197498⟩, ⟨false, 3423078710949197498⟩⟩, ⟨⟨false, 11493704574866027497⟩, ⟨false, 11493704574866027497⟩⟩, ⟨⟨false, 123785843952850307⟩, ⟨false, 123785843952850307⟩⟩, ⟨⟨false, 377776867289605951⟩, ⟨false, 377776867289605951⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S00G1B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G1B0.c
      ⟨⟨false, 3423078710949197498⟩, ⟨false, 3423078710949197498⟩⟩ ⟨⟨false, 11493704574866027497⟩, ⟨false, 11493704574866027497⟩⟩ ⟨⟨false, 123785843952850307⟩, ⟨false, 123785843952850307⟩⟩ ⟨⟨false, 377776867289605951⟩, ⟨false, 377776867289605951⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S00G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6, 25⟩, [(⟨false, 31549700449267814⟩, ⟨false, 113828560546133683⟩), (⟨false, 31232921703269423⟩, ⟨false, 112255610746543911⟩), (⟨false, 30915369704987583⟩, ⟨false, 110743076950753471⟩), (⟨false, 30598335326643415⟩, ⟨false, 109287798185742590⟩), (⟨false, 30282936869004389⟩, ⟨false, 107886289145240766⟩), (⟨false, 29970098376451451⟩, ⟨false, 106535522228252898⟩), (⟨false, 29660573345945099⟩, ⟨false, 105232708932842655⟩), (⟨false, 29355003241645593⟩, ⟨false, 103975252405014147⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S00G1B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G1B0.c
      ⟨⟨false, 3423078710949197498⟩, ⟨false, 3423078710949197498⟩⟩ ⟨⟨false, 11493704574866027497⟩, ⟨false, 11493704574866027497⟩⟩ ⟨⟨false, 123785843952850307⟩, ⟨false, 123785843952850307⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S00G1B0.highPanels =
      [some ⟨⟨6, 25⟩, ⟨2693, 3584⟩, [⟨false, 3897958840544365⟩, ⟨false, 3543286160260382⟩, ⟨false, 3226876048563726⟩, ⟨false, 2943884833625959⟩, ⟨false, 2690162800081190⟩, ⟨false, 2462145382425151⟩, ⟨false, 2256762632415422⟩, ⟨false, 2071363714986756⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S00G1B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G1B0.c
      ⟨⟨false, 3423078710949197498⟩, ⟨false, 3423078710949197498⟩⟩ ⟨⟨false, 11493704574866027497⟩, ⟨false, 11493704574866027497⟩⟩ ⟨⟨false, 123785843952850307⟩, ⟨false, 123785843952850307⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S00G1B0.highPanels =
      [some ⟨⟨2693, 3584⟩, ⟨1023, 1024⟩, [⟨false, 6926992235430416⟩, ⟨false, 6722585369539666⟩, ⟨false, 6530572122101963⟩, ⟨false, 6350460811417978⟩, ⟨false, 6182325562688405⟩, ⟨false, 6024163235704530⟩, ⟨false, 5875277633354923⟩, ⟨false, 5735031142374814⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S00G1B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ ⟨142278299, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨147619, 200000⟩ ⟨347619, 400000⟩ supTailN32To39S00G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6, 25⟩, [(⟨false, 31549700449267814⟩, ⟨false, 113828560546133683⟩), (⟨false, 31232921703269423⟩, ⟨false, 112255610746543911⟩), (⟨false, 30915369704987583⟩, ⟨false, 110743076950753471⟩), (⟨false, 30598335326643415⟩, ⟨false, 109287798185742590⟩), (⟨false, 30282936869004389⟩, ⟨false, 107886289145240766⟩), (⟨false, 29970098376451451⟩, ⟨false, 106535522228252898⟩), (⟨false, 29660573345945099⟩, ⟨false, 105232708932842655⟩), (⟨false, 29355003241645593⟩, ⟨false, 103975252405014147⟩)]⟩]
      [some ⟨⟨6, 25⟩, ⟨2693, 3584⟩, [⟨false, 3897958840544365⟩, ⟨false, 3543286160260382⟩, ⟨false, 3226876048563726⟩, ⟨false, 2943884833625959⟩, ⟨false, 2690162800081190⟩, ⟨false, 2462145382425151⟩, ⟨false, 2256762632415422⟩, ⟨false, 2071363714986756⟩]⟩,
      some ⟨⟨2693, 3584⟩, ⟨1023, 1024⟩, [⟨false, 6926992235430416⟩, ⟨false, 6722585369539666⟩, ⟨false, 6530572122101963⟩, ⟨false, 6350460811417978⟩, ⟨false, 6182325562688405⟩, ⟨false, 6024163235704530⟩, ⟨false, 5875277633354923⟩, ⟨false, 5735031142374814⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S00G1B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ ⟨142278299, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3756459173398988419⟩ ⟨147619, 200000⟩ ⟨347619, 400000⟩ supTailN32To39S00G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S00G1B0_bds supTailN32To39Sl00_a0_eq supTailN32To39Sl00_endN_eq supTailN32To39Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G1B0.c ⟨⟨false, 3423078710949197498⟩, ⟨false, 3423078710949197498⟩⟩ ⟨⟨false, 11493704574866027497⟩, ⟨false, 11493704574866027497⟩⟩ ⟨⟨false, 123785843952850307⟩, ⟨false, 123785843952850307⟩⟩ ⟨⟨false, 377776867289605951⟩, ⟨false, 377776867289605951⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S00G1B0.lowPanels)) (congrArg₂ List.append supTailN32To39S00G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G1B0.c ⟨⟨false, 3423078710949197498⟩, ⟨false, 3423078710949197498⟩⟩ ⟨⟨false, 11493704574866027497⟩, ⟨false, 11493704574866027497⟩⟩ ⟨⟨false, 123785843952850307⟩, ⟨false, 123785843952850307⟩⟩ ⟨⟨false, 377776867289605951⟩, ⟨false, 377776867289605951⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN32To39S00G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G1B0.c ⟨⟨false, 3423078710949197498⟩, ⟨false, 3423078710949197498⟩⟩ ⟨⟨false, 11493704574866027497⟩, ⟨false, 11493704574866027497⟩⟩ ⟨⟨false, 123785843952850307⟩, ⟨false, 123785843952850307⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S00G1B0.highPanels)) (congrArg₂ List.append supTailN32To39S00G1B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G1B0.c ⟨⟨false, 3423078710949197498⟩, ⟨false, 3423078710949197498⟩⟩ ⟨⟨false, 11493704574866027497⟩, ⟨false, 11493704574866027497⟩⟩ ⟨⟨false, 123785843952850307⟩, ⟨false, 123785843952850307⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S00G1B0.highPanels)) (congrArg₂ List.append supTailN32To39S00G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G1B0.c ⟨⟨false, 3423078710949197498⟩, ⟨false, 3423078710949197498⟩⟩ ⟨⟨false, 11493704574866027497⟩, ⟨false, 11493704574866027497⟩⟩ ⟨⟨false, 123785843952850307⟩, ⟨false, 123785843952850307⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S00G1B0.highPanels))) = []))))))
    supTailN32To39S00G1B0_fin

private theorem supTailN32To39S00G1_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ ⟨142278299, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3756459173398988419⟩ supTailN32To39S00G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S00G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S00G1B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S00G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN32To39S00G2_head :
    checkSupportHGroupHeader ⟨21, 10⟩ supTailN32To39S00G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S00G2B0_bds :
    computeSubcellBounds ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ ⟨142278299, 200000000⟩ ⟨false, 3756459173398988419⟩
      ⟨347619, 400000⟩ ⟨1, 1⟩ supTailN32To39S00G2B0 =
      some (⟨⟨false, 3504118414044663688⟩, ⟨false, 3504118414044663688⟩⟩, ⟨⟨false, 11596308672517118229⟩, ⟨false, 11596308672517118229⟩⟩, ⟨⟨false, 117045758248324779⟩, ⟨false, 117045758248324779⟩⟩, ⟨⟨false, 367348025321367250⟩, ⟨false, 367348025321367250⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S00G2B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G2B0.c
      ⟨⟨false, 3504118414044663688⟩, ⟨false, 3504118414044663688⟩⟩ ⟨⟨false, 11596308672517118229⟩, ⟨false, 11596308672517118229⟩⟩ ⟨⟨false, 117045758248324779⟩, ⟨false, 117045758248324779⟩⟩ ⟨⟨false, 367348025321367250⟩, ⟨false, 367348025321367250⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S00G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨241, 1024⟩, [(⟨false, 29571965356526073⟩, ⟨false, 114940539736077862⟩), (⟨false, 29302037677414212⟩, ⟨false, 113365354448917992⟩), (⟨false, 29029104154750924⟩, ⟨false, 111849445518674741⟩), (⟨false, 28754502968531601⟩, ⟨false, 110389393332254748⟩), (⟨false, 28479319568662559⟩, ⟨false, 108982131971040872⟩), (⟨false, 28204517659585367⟩, ⟨false, 107624802781653779⟩), (⟨false, 27930928937614684⟩, ⟨false, 106314738550073102⟩), (⟨false, 27659259595963546⟩, ⟨false, 105049450367366800⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S00G2B0_low1 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G2B0.c
      ⟨⟨false, 3504118414044663688⟩, ⟨false, 3504118414044663688⟩⟩ ⟨⟨false, 11596308672517118229⟩, ⟨false, 11596308672517118229⟩⟩ ⟨⟨false, 117045758248324779⟩, ⟨false, 117045758248324779⟩⟩ ⟨⟨false, 367348025321367250⟩, ⟨false, 367348025321367250⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S00G2B0.lowPanels =
      [some ⟨⟨241, 1024⟩, ⟨1, 4⟩, [(⟨false, 960673087461090⟩, ⟨false, 255336913554826⟩), (⟨false, 886428864843674⟩, ⟨false, 225819480072266⟩), (⟨false, 817243470268215⟩, ⟨false, 199721788219371⟩), (⟨false, 752873692346598⟩, ⟨false, 176646887814899⟩), (⟨false, 693070999784571⟩, ⟨false, 156243980886685⟩), (⟨false, 637585453841620⟩, ⟨false, 138203048175303⟩), (⟨false, 586168841319399⟩, ⟨false, 122250102010017⟩), (⟨false, 538577150819552⟩, ⟨false, 108142992471477⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S00G2B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G2B0.c
      ⟨⟨false, 3504118414044663688⟩, ⟨false, 3504118414044663688⟩⟩ ⟨⟨false, 11596308672517118229⟩, ⟨false, 11596308672517118229⟩⟩ ⟨⟨false, 117045758248324779⟩, ⟨false, 117045758248324779⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S00G2B0.highPanels =
      [some ⟨⟨1, 4⟩, ⟨5643, 8192⟩, [⟨false, 2419560299226739⟩, ⟨false, 2155915112370976⟩, ⟨false, 1924306313850357⟩, ⟨false, 1720422947951296⟩, ⟨false, 1540589121433988⟩, ⟨false, 1381662918180831⟩, ⟨false, 1240952473676802⟩, ⟨false, 1116146140104958⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S00G2B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G2B0.c
      ⟨⟨false, 3504118414044663688⟩, ⟨false, 3504118414044663688⟩⟩ ⟨⟨false, 11596308672517118229⟩, ⟨false, 11596308672517118229⟩⟩ ⟨⟨false, 117045758248324779⟩, ⟨false, 117045758248324779⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S00G2B0.highPanels =
      [some ⟨⟨5643, 8192⟩, ⟨1023, 1024⟩, [⟨false, 8391116746935834⟩, ⟨false, 8136218322078879⟩, ⟨false, 7897350006254194⟩, ⟨false, 7673189836693528⟩, ⟨false, 7462548022056182⟩, ⟨false, 7264352019798298⟩, ⟨false, 7077633442495966⟩, ⟨false, 6901516555809603⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S00G2B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ ⟨142278299, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨347619, 400000⟩ ⟨1, 1⟩ supTailN32To39S00G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨241, 1024⟩, [(⟨false, 29571965356526073⟩, ⟨false, 114940539736077862⟩), (⟨false, 29302037677414212⟩, ⟨false, 113365354448917992⟩), (⟨false, 29029104154750924⟩, ⟨false, 111849445518674741⟩), (⟨false, 28754502968531601⟩, ⟨false, 110389393332254748⟩), (⟨false, 28479319568662559⟩, ⟨false, 108982131971040872⟩), (⟨false, 28204517659585367⟩, ⟨false, 107624802781653779⟩), (⟨false, 27930928937614684⟩, ⟨false, 106314738550073102⟩), (⟨false, 27659259595963546⟩, ⟨false, 105049450367366800⟩)]⟩,
      some ⟨⟨241, 1024⟩, ⟨1, 4⟩, [(⟨false, 960673087461090⟩, ⟨false, 255336913554826⟩), (⟨false, 886428864843674⟩, ⟨false, 225819480072266⟩), (⟨false, 817243470268215⟩, ⟨false, 199721788219371⟩), (⟨false, 752873692346598⟩, ⟨false, 176646887814899⟩), (⟨false, 693070999784571⟩, ⟨false, 156243980886685⟩), (⟨false, 637585453841620⟩, ⟨false, 138203048175303⟩), (⟨false, 586168841319399⟩, ⟨false, 122250102010017⟩), (⟨false, 538577150819552⟩, ⟨false, 108142992471477⟩)]⟩]
      [some ⟨⟨1, 4⟩, ⟨5643, 8192⟩, [⟨false, 2419560299226739⟩, ⟨false, 2155915112370976⟩, ⟨false, 1924306313850357⟩, ⟨false, 1720422947951296⟩, ⟨false, 1540589121433988⟩, ⟨false, 1381662918180831⟩, ⟨false, 1240952473676802⟩, ⟨false, 1116146140104958⟩]⟩,
      some ⟨⟨5643, 8192⟩, ⟨1023, 1024⟩, [⟨false, 8391116746935834⟩, ⟨false, 8136218322078879⟩, ⟨false, 7897350006254194⟩, ⟨false, 7673189836693528⟩, ⟨false, 7462548022056182⟩, ⟨false, 7264352019798298⟩, ⟨false, 7077633442495966⟩, ⟨false, 6901516555809603⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S00G2B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ ⟨142278299, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3756459173398988419⟩ ⟨347619, 400000⟩ ⟨1, 1⟩ supTailN32To39S00G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S00G2B0_bds supTailN32To39Sl00_a0_eq supTailN32To39Sl00_endN_eq supTailN32To39Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G2B0.c ⟨⟨false, 3504118414044663688⟩, ⟨false, 3504118414044663688⟩⟩ ⟨⟨false, 11596308672517118229⟩, ⟨false, 11596308672517118229⟩⟩ ⟨⟨false, 117045758248324779⟩, ⟨false, 117045758248324779⟩⟩ ⟨⟨false, 367348025321367250⟩, ⟨false, 367348025321367250⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S00G2B0.lowPanels)) (congrArg₂ List.append supTailN32To39S00G2B0_low0 (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G2B0.c ⟨⟨false, 3504118414044663688⟩, ⟨false, 3504118414044663688⟩⟩ ⟨⟨false, 11596308672517118229⟩, ⟨false, 11596308672517118229⟩⟩ ⟨⟨false, 117045758248324779⟩, ⟨false, 117045758248324779⟩⟩ ⟨⟨false, 367348025321367250⟩, ⟨false, 367348025321367250⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S00G2B0.lowPanels)) (congrArg₂ List.append supTailN32To39S00G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G2B0.c ⟨⟨false, 3504118414044663688⟩, ⟨false, 3504118414044663688⟩⟩ ⟨⟨false, 11596308672517118229⟩, ⟨false, 11596308672517118229⟩⟩ ⟨⟨false, 117045758248324779⟩, ⟨false, 117045758248324779⟩⟩ ⟨⟨false, 367348025321367250⟩, ⟨false, 367348025321367250⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S00G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G2B0.c ⟨⟨false, 3504118414044663688⟩, ⟨false, 3504118414044663688⟩⟩ ⟨⟨false, 11596308672517118229⟩, ⟨false, 11596308672517118229⟩⟩ ⟨⟨false, 117045758248324779⟩, ⟨false, 117045758248324779⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S00G2B0.highPanels)) (congrArg₂ List.append supTailN32To39S00G2B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G2B0.c ⟨⟨false, 3504118414044663688⟩, ⟨false, 3504118414044663688⟩⟩ ⟨⟨false, 11596308672517118229⟩, ⟨false, 11596308672517118229⟩⟩ ⟨⟨false, 117045758248324779⟩, ⟨false, 117045758248324779⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S00G2B0.highPanels)) (congrArg₂ List.append supTailN32To39S00G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ supTailN32To39S00G2B0.c ⟨⟨false, 3504118414044663688⟩, ⟨false, 3504118414044663688⟩⟩ ⟨⟨false, 11596308672517118229⟩, ⟨false, 11596308672517118229⟩⟩ ⟨⟨false, 117045758248324779⟩, ⟨false, 117045758248324779⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S00G2B0.highPanels))) = []))))))
    supTailN32To39S00G2B0_fin

private theorem supTailN32To39S00G2_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ ⟨21, 10⟩ ⟨67, 10⟩ ⟨142278299, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3756459173398988419⟩ supTailN32To39S00G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S00G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S00G2B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S00G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN32To39Strip00_ok :
    checkSupportStripSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip00 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN32To39Strip00_head supTailN32To39Strip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN32To39S00G0, supTailN32To39S00G1, supTailN32To39S00G2] at hgrp
  cases hgrp with
  | head => exact supTailN32To39S00G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN32To39S00G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN32To39S00G2_ok
      | tail _ hgrp =>
        nomatch hgrp

private theorem supTailN32To39Strip01_dbase :
    computeStripDBaseHi supTailN32To39Strip01.rhoLo supTailN32To39Strip01.rhoHi supTailN32To39Strip01.R
      supTailN32To39Strip01.bRhoHiHi supTailN32To39Strip01.bRhoLoHi supTailN32To39Strip01.sRhoLo = some ⟨false, 3991382060757668478⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip01_head :
    checkSupportStripHeader [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip01 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S01G0_head :
    checkSupportHGroupHeader ⟨23, 10⟩ supTailN32To39S01G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S01G0B0_bds :
    computeSubcellBounds ⟨21, 10⟩ ⟨23, 10⟩ ⟨71, 10⟩ ⟨672772613, 1000000000⟩ ⟨false, 3991382060757668478⟩
      ⟨21739, 50000⟩ ⟨1, 1⟩ supTailN32To39S01G0B0 =
      some (⟨⟨false, 3804640965202595021⟩, ⟨false, 3804640965202595021⟩⟩, ⟨⟨false, 14091886490453136388⟩, ⟨false, 14091886490453136388⟩⟩, ⟨⟨false, 154919888391666478⟩, ⟨false, 154919888391666478⟩⟩, ⟨⟨false, 422623320248711457⟩, ⟨false, 422623320248711457⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S01G0B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨21, 10⟩ ⟨23, 10⟩ ⟨71, 10⟩ supTailN32To39S01G0B0.c
      ⟨⟨false, 3804640965202595021⟩, ⟨false, 3804640965202595021⟩⟩ ⟨⟨false, 14091886490453136388⟩, ⟨false, 14091886490453136388⟩⟩ ⟨⟨false, 154919888391666478⟩, ⟨false, 154919888391666478⟩⟩ ⟨⟨false, 422623320248711457⟩, ⟨false, 422623320248711457⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S01G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1273, 6400⟩, [(⟨false, 26799789996490189⟩, ⟨false, 121746927106962752⟩), (⟨false, 26817701126472076⟩, ⟨false, 120297977686297923⟩), (⟨false, 26819472501596126⟩, ⟨false, 118891352088788449⟩), (⟨false, 26806495189378281⟩, ⟨false, 117525364335526561⟩), (⟨false, 26780061431324636⟩, ⟨false, 116198440141171719⟩), (⟨false, 26741370275230656⟩, ⟨false, 114909333155152540⟩), (⟨false, 26691554928535497⟩, ⟨false, 113656273150762322⟩), (⟨false, 26631654232356674⟩, ⟨false, 112437863623952016⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S01G0B0_low1 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨21, 10⟩ ⟨23, 10⟩ ⟨71, 10⟩ supTailN32To39S01G0B0.c
      ⟨⟨false, 3804640965202595021⟩, ⟨false, 3804640965202595021⟩⟩ ⟨⟨false, 14091886490453136388⟩, ⟨false, 14091886490453136388⟩⟩ ⟨⟨false, 154919888391666478⟩, ⟨false, 154919888391666478⟩⟩ ⟨⟨false, 422623320248711457⟩, ⟨false, 422623320248711457⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S01G0B0.lowPanels =
      [some ⟨⟨1273, 6400⟩, ⟨13, 50⟩, [(⟨false, 7843431896685259⟩, ⟨false, 3203336242717833⟩), (⟨false, 7471128642328166⟩, ⟨false, 2940561549434036⟩), (⟨false, 7112713252993307⟩, ⟨false, 2699994503401139⟩), (⟨false, 6768459561083739⟩, ⟨false, 2479709810446275⟩), (⟨false, 6438952402179614⟩, ⟨false, 2277952836970017⟩), (⟨false, 6123934926479321⟩, ⟨false, 2093124179407259⟩), (⟨false, 5823407620912166⟩, ⟨false, 1923765654389047⟩), (⟨false, 5537361673229340⟩, ⟨false, 1768547576583782⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S01G0B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨21, 10⟩ ⟨23, 10⟩ ⟨71, 10⟩ supTailN32To39S01G0B0.c
      ⟨⟨false, 3804640965202595021⟩, ⟨false, 3804640965202595021⟩⟩ ⟨⟨false, 14091886490453136388⟩, ⟨false, 14091886490453136388⟩⟩ ⟨⟨false, 154919888391666478⟩, ⟨false, 154919888391666478⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S01G0B0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨5671, 8192⟩, [⟨false, 4293073426383270⟩, ⟨false, 3862217642146944⟩, ⟨false, 3480015794572802⟩, ⟨false, 3140362592791651⟩, ⟨false, 2837985914033429⟩, ⟨false, 2568325678339169⟩, ⟨false, 2327431191859582⟩, ⟨false, 2111874037335680⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S01G0B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨21, 10⟩ ⟨23, 10⟩ ⟨71, 10⟩ supTailN32To39S01G0B0.c
      ⟨⟨false, 3804640965202595021⟩, ⟨false, 3804640965202595021⟩⟩ ⟨⟨false, 14091886490453136388⟩, ⟨false, 14091886490453136388⟩⟩ ⟨⟨false, 154919888391666478⟩, ⟨false, 154919888391666478⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S01G0B0.highPanels =
      [some ⟨⟨5671, 8192⟩, ⟨1023, 1024⟩, [⟨false, 9252653364442173⟩, ⟨false, 8951648141511814⟩, ⟨false, 8668840667778331⟩, ⟨false, 8402819008826015⟩, ⟨false, 8152300072489518⟩, ⟨false, 7916116614272814⟩, ⟨false, 7693205643375317⟩, ⟨false, 7482598071305480⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S01G0B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨21, 10⟩ ⟨23, 10⟩ ⟨71, 10⟩ ⟨672772613, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨21739, 50000⟩ ⟨1, 1⟩ supTailN32To39S01G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1273, 6400⟩, [(⟨false, 26799789996490189⟩, ⟨false, 121746927106962752⟩), (⟨false, 26817701126472076⟩, ⟨false, 120297977686297923⟩), (⟨false, 26819472501596126⟩, ⟨false, 118891352088788449⟩), (⟨false, 26806495189378281⟩, ⟨false, 117525364335526561⟩), (⟨false, 26780061431324636⟩, ⟨false, 116198440141171719⟩), (⟨false, 26741370275230656⟩, ⟨false, 114909333155152540⟩), (⟨false, 26691554928535497⟩, ⟨false, 113656273150762322⟩), (⟨false, 26631654232356674⟩, ⟨false, 112437863623952016⟩)]⟩,
      some ⟨⟨1273, 6400⟩, ⟨13, 50⟩, [(⟨false, 7843431896685259⟩, ⟨false, 3203336242717833⟩), (⟨false, 7471128642328166⟩, ⟨false, 2940561549434036⟩), (⟨false, 7112713252993307⟩, ⟨false, 2699994503401139⟩), (⟨false, 6768459561083739⟩, ⟨false, 2479709810446275⟩), (⟨false, 6438952402179614⟩, ⟨false, 2277952836970017⟩), (⟨false, 6123934926479321⟩, ⟨false, 2093124179407259⟩), (⟨false, 5823407620912166⟩, ⟨false, 1923765654389047⟩), (⟨false, 5537361673229340⟩, ⟨false, 1768547576583782⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨5671, 8192⟩, [⟨false, 4293073426383270⟩, ⟨false, 3862217642146944⟩, ⟨false, 3480015794572802⟩, ⟨false, 3140362592791651⟩, ⟨false, 2837985914033429⟩, ⟨false, 2568325678339169⟩, ⟨false, 2327431191859582⟩, ⟨false, 2111874037335680⟩]⟩,
      some ⟨⟨5671, 8192⟩, ⟨1023, 1024⟩, [⟨false, 9252653364442173⟩, ⟨false, 8951648141511814⟩, ⟨false, 8668840667778331⟩, ⟨false, 8402819008826015⟩, ⟨false, 8152300072489518⟩, ⟨false, 7916116614272814⟩, ⟨false, 7693205643375317⟩, ⟨false, 7482598071305480⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S01G0B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨21, 10⟩ ⟨23, 10⟩ ⟨71, 10⟩ ⟨672772613, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3991382060757668478⟩ ⟨21739, 50000⟩ ⟨1, 1⟩ supTailN32To39S01G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S01G0B0_bds supTailN32To39Sl00_a0_eq supTailN32To39Sl00_endN_eq supTailN32To39Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨21, 10⟩ ⟨23, 10⟩ ⟨71, 10⟩ supTailN32To39S01G0B0.c ⟨⟨false, 3804640965202595021⟩, ⟨false, 3804640965202595021⟩⟩ ⟨⟨false, 14091886490453136388⟩, ⟨false, 14091886490453136388⟩⟩ ⟨⟨false, 154919888391666478⟩, ⟨false, 154919888391666478⟩⟩ ⟨⟨false, 422623320248711457⟩, ⟨false, 422623320248711457⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S01G0B0.lowPanels)) (congrArg₂ List.append supTailN32To39S01G0B0_low0 (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨21, 10⟩ ⟨23, 10⟩ ⟨71, 10⟩ supTailN32To39S01G0B0.c ⟨⟨false, 3804640965202595021⟩, ⟨false, 3804640965202595021⟩⟩ ⟨⟨false, 14091886490453136388⟩, ⟨false, 14091886490453136388⟩⟩ ⟨⟨false, 154919888391666478⟩, ⟨false, 154919888391666478⟩⟩ ⟨⟨false, 422623320248711457⟩, ⟨false, 422623320248711457⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S01G0B0.lowPanels)) (congrArg₂ List.append supTailN32To39S01G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨21, 10⟩ ⟨23, 10⟩ ⟨71, 10⟩ supTailN32To39S01G0B0.c ⟨⟨false, 3804640965202595021⟩, ⟨false, 3804640965202595021⟩⟩ ⟨⟨false, 14091886490453136388⟩, ⟨false, 14091886490453136388⟩⟩ ⟨⟨false, 154919888391666478⟩, ⟨false, 154919888391666478⟩⟩ ⟨⟨false, 422623320248711457⟩, ⟨false, 422623320248711457⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S01G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨21, 10⟩ ⟨23, 10⟩ ⟨71, 10⟩ supTailN32To39S01G0B0.c ⟨⟨false, 3804640965202595021⟩, ⟨false, 3804640965202595021⟩⟩ ⟨⟨false, 14091886490453136388⟩, ⟨false, 14091886490453136388⟩⟩ ⟨⟨false, 154919888391666478⟩, ⟨false, 154919888391666478⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S01G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S01G0B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨21, 10⟩ ⟨23, 10⟩ ⟨71, 10⟩ supTailN32To39S01G0B0.c ⟨⟨false, 3804640965202595021⟩, ⟨false, 3804640965202595021⟩⟩ ⟨⟨false, 14091886490453136388⟩, ⟨false, 14091886490453136388⟩⟩ ⟨⟨false, 154919888391666478⟩, ⟨false, 154919888391666478⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S01G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S01G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨21, 10⟩ ⟨23, 10⟩ ⟨71, 10⟩ supTailN32To39S01G0B0.c ⟨⟨false, 3804640965202595021⟩, ⟨false, 3804640965202595021⟩⟩ ⟨⟨false, 14091886490453136388⟩, ⟨false, 14091886490453136388⟩⟩ ⟨⟨false, 154919888391666478⟩, ⟨false, 154919888391666478⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S01G0B0.highPanels))) = []))))))
    supTailN32To39S01G0B0_fin

private theorem supTailN32To39S01G0_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨21, 10⟩ ⟨23, 10⟩ ⟨71, 10⟩ ⟨672772613, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3991382060757668478⟩ supTailN32To39S01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S01G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S01G0B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S01G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN32To39Strip01_ok :
    checkSupportStripSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip01 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN32To39Strip01_head supTailN32To39Strip01_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN32To39S01G0] at hgrp
  cases hgrp with
  | head => exact supTailN32To39S01G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN32To39Strip02_dbase :
    computeStripDBaseHi supTailN32To39Strip02.rhoLo supTailN32To39Strip02.rhoHi supTailN32To39Strip02.R
      supTailN32To39Strip02.bRhoHiHi supTailN32To39Strip02.bRhoLoHi supTailN32To39Strip02.sRhoLo = some ⟨false, 4228916146805952105⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip02_head :
    checkSupportStripHeader [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip02 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S02G0_head :
    checkSupportHGroupHeader ⟨5, 2⟩ supTailN32To39S02G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S02G0B0_bds :
    computeSubcellBounds ⟨23, 10⟩ ⟨5, 2⟩ ⟨15, 2⟩ ⟨39841163, 62500000⟩ ⟨false, 4228916146805952105⟩
      ⟨2, 5⟩ ⟨1, 1⟩ supTailN32To39S02G0B0 =
      some (⟨⟨false, 4035225266123964416⟩, ⟨false, 4035225266123964416⟩⟩, ⟨⟨false, 16771405012327727104⟩, ⟨false, 16771405012327727104⟩⟩, ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩, ⟨⟨false, 464505069819181890⟩, ⟨false, 464505069819181890⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S02G0B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨23, 10⟩ ⟨5, 2⟩ ⟨15, 2⟩ supTailN32To39S02G0B0.c
      ⟨⟨false, 4035225266123964416⟩, ⟨false, 4035225266123964416⟩⟩ ⟨⟨false, 16771405012327727104⟩, ⟨false, 16771405012327727104⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 464505069819181890⟩, ⟨false, 464505069819181890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S02G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨27, 100⟩, [(⟨false, 40290499378301246⟩, ⟨false, 131577771040503477⟩), (⟨false, 39940529060439200⟩, ⟨false, 129800884932527799⟩), (⟨false, 39583946167274874⟩, ⟨false, 128090195683876952⟩), (⟨false, 39222730217791951⟩, ⟨false, 126442058804467074⟩), (⟨false, 38858607764335345⟩, ⟨false, 124853075548697106⟩), (⟨false, 38493084452431753⟩, ⟨false, 123320074237601911⟩), (⟨false, 38127467535232133⟩, ⟨false, 121840350599810388⟩), (⟨false, 37762896337274030⟩, ⟨false, 120410985514888444⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S02G0B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨23, 10⟩ ⟨5, 2⟩ ⟨15, 2⟩ supTailN32To39S02G0B0.c
      ⟨⟨false, 4035225266123964416⟩, ⟨false, 4035225266123964416⟩⟩ ⟨⟨false, 16771405012327727104⟩, ⟨false, 16771405012327727104⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S02G0B0.highPanels =
      [some ⟨⟨27, 100⟩, ⟨3009, 4096⟩, [⟨false, 6512992732494678⟩, ⟨false, 5904167094171356⟩, ⟨false, 5361238524924058⟩, ⟨false, 4876363879721486⟩, ⟨false, 4442692385896554⟩, ⟨false, 4054234457660506⟩, ⟨false, 3705748468320620⟩, ⟨false, 3392642949088563⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S02G0B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨23, 10⟩ ⟨5, 2⟩ ⟨15, 2⟩ supTailN32To39S02G0B0.c
      ⟨⟨false, 4035225266123964416⟩, ⟨false, 4035225266123964416⟩⟩ ⟨⟨false, 16771405012327727104⟩, ⟨false, 16771405012327727104⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S02G0B0.highPanels =
      [some ⟨⟨3009, 4096⟩, ⟨1023, 1024⟩, [⟨false, 10663775402244779⟩, ⟨false, 10355571819903890⟩, ⟨false, 10063423583613650⟩, ⟨false, 9785827084305105⟩, ⟨false, 9521892828424368⟩, ⟨false, 9270793179395933⟩, ⟨false, 9031757713304878⟩, ⟨false, 8804068940953395⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S02G0B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨23, 10⟩ ⟨5, 2⟩ ⟨15, 2⟩ ⟨39841163, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2, 5⟩ ⟨1, 1⟩ supTailN32To39S02G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨27, 100⟩, [(⟨false, 40290499378301246⟩, ⟨false, 131577771040503477⟩), (⟨false, 39940529060439200⟩, ⟨false, 129800884932527799⟩), (⟨false, 39583946167274874⟩, ⟨false, 128090195683876952⟩), (⟨false, 39222730217791951⟩, ⟨false, 126442058804467074⟩), (⟨false, 38858607764335345⟩, ⟨false, 124853075548697106⟩), (⟨false, 38493084452431753⟩, ⟨false, 123320074237601911⟩), (⟨false, 38127467535232133⟩, ⟨false, 121840350599810388⟩), (⟨false, 37762896337274030⟩, ⟨false, 120410985514888444⟩)]⟩]
      [some ⟨⟨27, 100⟩, ⟨3009, 4096⟩, [⟨false, 6512992732494678⟩, ⟨false, 5904167094171356⟩, ⟨false, 5361238524924058⟩, ⟨false, 4876363879721486⟩, ⟨false, 4442692385896554⟩, ⟨false, 4054234457660506⟩, ⟨false, 3705748468320620⟩, ⟨false, 3392642949088563⟩]⟩,
      some ⟨⟨3009, 4096⟩, ⟨1023, 1024⟩, [⟨false, 10663775402244779⟩, ⟨false, 10355571819903890⟩, ⟨false, 10063423583613650⟩, ⟨false, 9785827084305105⟩, ⟨false, 9521892828424368⟩, ⟨false, 9270793179395933⟩, ⟨false, 9031757713304878⟩, ⟨false, 8804068940953395⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S02G0B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨23, 10⟩ ⟨5, 2⟩ ⟨15, 2⟩ ⟨39841163, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4228916146805952105⟩ ⟨2, 5⟩ ⟨1, 1⟩ supTailN32To39S02G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S02G0B0_bds supTailN32To39Sl00_a0_eq supTailN32To39Sl00_endN_eq supTailN32To39Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨23, 10⟩ ⟨5, 2⟩ ⟨15, 2⟩ supTailN32To39S02G0B0.c ⟨⟨false, 4035225266123964416⟩, ⟨false, 4035225266123964416⟩⟩ ⟨⟨false, 16771405012327727104⟩, ⟨false, 16771405012327727104⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 464505069819181890⟩, ⟨false, 464505069819181890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S02G0B0.lowPanels)) (congrArg₂ List.append supTailN32To39S02G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨23, 10⟩ ⟨5, 2⟩ ⟨15, 2⟩ supTailN32To39S02G0B0.c ⟨⟨false, 4035225266123964416⟩, ⟨false, 4035225266123964416⟩⟩ ⟨⟨false, 16771405012327727104⟩, ⟨false, 16771405012327727104⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 464505069819181890⟩, ⟨false, 464505069819181890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN32To39S02G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨23, 10⟩ ⟨5, 2⟩ ⟨15, 2⟩ supTailN32To39S02G0B0.c ⟨⟨false, 4035225266123964416⟩, ⟨false, 4035225266123964416⟩⟩ ⟨⟨false, 16771405012327727104⟩, ⟨false, 16771405012327727104⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S02G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S02G0B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨23, 10⟩ ⟨5, 2⟩ ⟨15, 2⟩ supTailN32To39S02G0B0.c ⟨⟨false, 4035225266123964416⟩, ⟨false, 4035225266123964416⟩⟩ ⟨⟨false, 16771405012327727104⟩, ⟨false, 16771405012327727104⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S02G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S02G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨23, 10⟩ ⟨5, 2⟩ ⟨15, 2⟩ supTailN32To39S02G0B0.c ⟨⟨false, 4035225266123964416⟩, ⟨false, 4035225266123964416⟩⟩ ⟨⟨false, 16771405012327727104⟩, ⟨false, 16771405012327727104⟩⟩ ⟨⟨false, 187146270605213634⟩, ⟨false, 187146270605213634⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S02G0B0.highPanels))) = []))))))
    supTailN32To39S02G0B0_fin

private theorem supTailN32To39S02G0_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨23, 10⟩ ⟨5, 2⟩ ⟨15, 2⟩ ⟨39841163, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4228916146805952105⟩ supTailN32To39S02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S02G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S02G0B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S02G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN32To39Strip02_ok :
    checkSupportStripSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip02 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN32To39Strip02_head supTailN32To39Strip02_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN32To39S02G0] at hgrp
  cases hgrp with
  | head => exact supTailN32To39S02G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN32To39Strip03_dbase :
    computeStripDBaseHi supTailN32To39Strip03.rhoLo supTailN32To39Strip03.rhoHi supTailN32To39Strip03.R
      supTailN32To39Strip03.bRhoHiHi supTailN32To39Strip03.bRhoLoHi supTailN32To39Strip03.sRhoLo = some ⟨false, 4468665441803526647⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip03_head :
    checkSupportStripHeader [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip03 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S03G0_head :
    checkSupportHGroupHeader ⟨27, 10⟩ supTailN32To39S03G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S03G0B0_bds :
    computeSubcellBounds ⟨5, 2⟩ ⟨27, 10⟩ ⟨79, 10⟩ ⟨605121479, 1000000000⟩ ⟨false, 4468665441803526647⟩
      ⟨37037, 100000⟩ ⟨1, 1⟩ supTailN32To39S03G0B0 =
      some (⟨⟨false, 4265809567045333812⟩, ⟨false, 4265809567045333812⟩⟩, ⟨⟨false, 19634939486254965282⟩, ⟨false, 19634939486254965282⟩⟩, ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩, ⟨⟨false, 505616950143890286⟩, ⟨false, 505616950143890286⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S03G0B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨5, 2⟩ ⟨27, 10⟩ ⟨79, 10⟩ supTailN32To39S03G0B0.c
      ⟨⟨false, 4265809567045333812⟩, ⟨false, 4265809567045333812⟩⟩ ⟨⟨false, 19634939486254965282⟩, ⟨false, 19634939486254965282⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 505616950143890286⟩, ⟨false, 505616950143890286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S03G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7, 25⟩, [(⟨false, 46222573546365766⟩, ⟨false, 138804982050392122⟩), (⟨false, 45935271651453532⟩, ⟨false, 136956511489006052⟩), (⟨false, 45637664497703730⟩, ⟨false, 135175793962157503⟩), (⟨false, 45332071319074329⟩, ⟨false, 133459189192654644⟩), (⟨false, 45020543171429656⟩, ⟨false, 131803971349720523⟩), (⟨false, 44704890210394289⟩, ⟨false, 130208659886148347⟩), (⟨false, 44396258058260031⟩, ⟨false, 128668033489382710⟩), (⟨false, 44090445866281037⟩, ⟨false, 127179303090478110⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S03G0B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨5, 2⟩ ⟨27, 10⟩ ⟨79, 10⟩ supTailN32To39S03G0B0.c
      ⟨⟨false, 4265809567045333812⟩, ⟨false, 4265809567045333812⟩⟩ ⟨⟨false, 19634939486254965282⟩, ⟨false, 19634939486254965282⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S03G0B0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨6389, 8192⟩, [⟨false, 10034277042363669⟩, ⟨false, 9154587425291544⟩, ⟨false, 8362325280892780⟩, ⟨false, 7648084107670812⟩, ⟨false, 7003525645352134⟩, ⟨false, 6421253385066487⟩, ⟨false, 5894701588951570⟩, ⟨false, 5418037860319877⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S03G0B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨5, 2⟩ ⟨27, 10⟩ ⟨79, 10⟩ supTailN32To39S03G0B0.c
      ⟨⟨false, 4265809567045333812⟩, ⟨false, 4265809567045333812⟩⟩ ⟨⟨false, 19634939486254965282⟩, ⟨false, 19634939486254965282⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S03G0B0.highPanels =
      [some ⟨⟨6389, 8192⟩, ⟨1023, 1024⟩, [⟨false, 10599077150444742⟩, ⟨false, 10343827683753904⟩, ⟨false, 10098277193233369⟩, ⟨false, 9861985600180882⟩, ⟨false, 9635071032566684⟩, ⟨false, 9417834077125094⟩, ⟨false, 9208745360848110⟩, ⟨false, 9007444921420585⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S03G0B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨5, 2⟩ ⟨27, 10⟩ ⟨79, 10⟩ ⟨605121479, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨37037, 100000⟩ ⟨1, 1⟩ supTailN32To39S03G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7, 25⟩, [(⟨false, 46222573546365766⟩, ⟨false, 138804982050392122⟩), (⟨false, 45935271651453532⟩, ⟨false, 136956511489006052⟩), (⟨false, 45637664497703730⟩, ⟨false, 135175793962157503⟩), (⟨false, 45332071319074329⟩, ⟨false, 133459189192654644⟩), (⟨false, 45020543171429656⟩, ⟨false, 131803971349720523⟩), (⟨false, 44704890210394289⟩, ⟨false, 130208659886148347⟩), (⟨false, 44396258058260031⟩, ⟨false, 128668033489382710⟩), (⟨false, 44090445866281037⟩, ⟨false, 127179303090478110⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨6389, 8192⟩, [⟨false, 10034277042363669⟩, ⟨false, 9154587425291544⟩, ⟨false, 8362325280892780⟩, ⟨false, 7648084107670812⟩, ⟨false, 7003525645352134⟩, ⟨false, 6421253385066487⟩, ⟨false, 5894701588951570⟩, ⟨false, 5418037860319877⟩]⟩,
      some ⟨⟨6389, 8192⟩, ⟨1023, 1024⟩, [⟨false, 10599077150444742⟩, ⟨false, 10343827683753904⟩, ⟨false, 10098277193233369⟩, ⟨false, 9861985600180882⟩, ⟨false, 9635071032566684⟩, ⟨false, 9417834077125094⟩, ⟨false, 9208745360848110⟩, ⟨false, 9007444921420585⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S03G0B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨5, 2⟩ ⟨27, 10⟩ ⟨79, 10⟩ ⟨605121479, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4468665441803526647⟩ ⟨37037, 100000⟩ ⟨1, 1⟩ supTailN32To39S03G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S03G0B0_bds supTailN32To39Sl00_a0_eq supTailN32To39Sl00_endN_eq supTailN32To39Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨5, 2⟩ ⟨27, 10⟩ ⟨79, 10⟩ supTailN32To39S03G0B0.c ⟨⟨false, 4265809567045333812⟩, ⟨false, 4265809567045333812⟩⟩ ⟨⟨false, 19634939486254965282⟩, ⟨false, 19634939486254965282⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 505616950143890286⟩, ⟨false, 505616950143890286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S03G0B0.lowPanels)) (congrArg₂ List.append supTailN32To39S03G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨5, 2⟩ ⟨27, 10⟩ ⟨79, 10⟩ supTailN32To39S03G0B0.c ⟨⟨false, 4265809567045333812⟩, ⟨false, 4265809567045333812⟩⟩ ⟨⟨false, 19634939486254965282⟩, ⟨false, 19634939486254965282⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 505616950143890286⟩, ⟨false, 505616950143890286⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN32To39S03G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨5, 2⟩ ⟨27, 10⟩ ⟨79, 10⟩ supTailN32To39S03G0B0.c ⟨⟨false, 4265809567045333812⟩, ⟨false, 4265809567045333812⟩⟩ ⟨⟨false, 19634939486254965282⟩, ⟨false, 19634939486254965282⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S03G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S03G0B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨5, 2⟩ ⟨27, 10⟩ ⟨79, 10⟩ supTailN32To39S03G0B0.c ⟨⟨false, 4265809567045333812⟩, ⟨false, 4265809567045333812⟩⟩ ⟨⟨false, 19634939486254965282⟩, ⟨false, 19634939486254965282⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S03G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S03G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨5, 2⟩ ⟨27, 10⟩ ⟨79, 10⟩ supTailN32To39S03G0B0.c ⟨⟨false, 4265809567045333812⟩, ⟨false, 4265809567045333812⟩⟩ ⟨⟨false, 19634939486254965282⟩, ⟨false, 19634939486254965282⟩⟩ ⟨⟨false, 221739727510752676⟩, ⟨false, 221739727510752676⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S03G0B0.highPanels))) = []))))))
    supTailN32To39S03G0B0_fin

private theorem supTailN32To39S03G0_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨5, 2⟩ ⟨27, 10⟩ ⟨79, 10⟩ ⟨605121479, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4468665441803526647⟩ supTailN32To39S03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S03G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S03G0B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S03G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN32To39Strip03_ok :
    checkSupportStripSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip03 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN32To39Strip03_head supTailN32To39Strip03_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN32To39S03G0] at hgrp
  cases hgrp with
  | head => exact supTailN32To39S03G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
