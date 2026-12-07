module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.Finite12To14.OwnCapData

@[expose] public section

namespace BerryEsseen.Data.Finite12To14

private theorem supOwnCap12To14_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnCap12To14_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnCap12To14_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03_dbase :
    computeStripDBaseHi supOwnBN_03Strip.rhoLo supOwnBN_03Strip.rhoHi supOwnBN_03Strip.R
      supOwnBN_03Strip.bRhoHiHi supOwnBN_03Strip.bRhoLoHi supOwnBN_03Strip.sRhoLo = some ⟨false, 2395348489568463702⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_03Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_03G0_head :
    checkSupportHGroupHeader ⟨223, 200⟩ Data.Finite15To19.supOwnBN_03G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_03B0_bds :
    computeSubcellBounds ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ⟨240658407, 250000000⟩ ⟨false, 2395348489568463702⟩ ⟨44843, 50000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_03B0 =
      some (⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩, ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩, ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩, ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_03B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 60471363329905⟩, ⟨false, 27018305742328046⟩), (⟨false, 65399077584070⟩, ⟨false, 26991740530365354⟩), (⟨false, 70309882127966⟩, ⟨false, 26965220174825176⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_03B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4884581149288997⟩, ⟨false, 77478271957070788⟩), (⟨false, 5084305115084797⟩, ⟨false, 75602096130346809⟩), (⟨false, 5262880361658947⟩, ⟨false, 73796882650763254⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_03B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4441395290514655⟩, ⟨false, 14833749657270035⟩), (⟨false, 4322025178842883⟩, ⟨false, 13414102635862620⟩), (⟨false, 4182858356685968⟩, ⟨false, 12135170590305747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_03B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3199215937699938⟩, ⟨false, 5248583186974242⟩), (⟨false, 2860782782940074⟩, ⟨false, 4380727779231452⟩), (⟨false, 2545097742241888⟩, ⟨false, 3658916059538952⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_03B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1514176961732866⟩, ⟨false, 1389708034339800⟩), (⟨false, 1212197014642987⟩, ⟨false, 1045623315488856⟩), (⟨false, 965813688197612⟩, ⟨false, 787557681925374⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_03B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 260197226817762⟩, ⟨false, 163763874216633⟩, ⟨false, 103516486504698⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_03B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 764504602536⟩, ⟨false, 301264318174⟩, ⟨false, 119383818781⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_03B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 1007161764026⟩, ⟨false, 428852637257⟩, ⟨false, 185658590905⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_03B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11276043361115361⟩, ⟨false, 10414303352513360⟩, ⟨false, 9679528306231820⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ⟨240658407, 250000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨44843, 50000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_03B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 60471363329905⟩, ⟨false, 27018305742328046⟩), (⟨false, 65399077584070⟩, ⟨false, 26991740530365354⟩), (⟨false, 70309882127966⟩, ⟨false, 26965220174825176⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4884581149288997⟩, ⟨false, 77478271957070788⟩), (⟨false, 5084305115084797⟩, ⟨false, 75602096130346809⟩), (⟨false, 5262880361658947⟩, ⟨false, 73796882650763254⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4441395290514655⟩, ⟨false, 14833749657270035⟩), (⟨false, 4322025178842883⟩, ⟨false, 13414102635862620⟩), (⟨false, 4182858356685968⟩, ⟨false, 12135170590305747⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3199215937699938⟩, ⟨false, 5248583186974242⟩), (⟨false, 2860782782940074⟩, ⟨false, 4380727779231452⟩), (⟨false, 2545097742241888⟩, ⟨false, 3658916059538952⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1514176961732866⟩, ⟨false, 1389708034339800⟩), (⟨false, 1212197014642987⟩, ⟨false, 1045623315488856⟩), (⟨false, 965813688197612⟩, ⟨false, 787557681925374⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 260197226817762⟩, ⟨false, 163763874216633⟩, ⟨false, 103516486504698⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 764504602536⟩, ⟨false, 301264318174⟩, ⟨false, 119383818781⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 1007161764026⟩, ⟨false, 428852637257⟩, ⟨false, 185658590905⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11276043361115361⟩, ⟨false, 10414303352513360⟩, ⟨false, 9679528306231820⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_03B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ⟨240658407, 250000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2395348489568463702⟩ ⟨44843, 50000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_03B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_03B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_03B0.lowPanels) (congrArg₂ List.append supOwnBN_03B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_03B0.lowPanels) (congrArg₂ List.append supOwnBN_03B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_03B0.lowPanels) (congrArg₂ List.append supOwnBN_03B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_03B0.lowPanels) (congrArg₂ List.append supOwnBN_03B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_03B0.lowPanels) (congrArg₂ List.append supOwnBN_03B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnBN_03B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_03B0.highPanels) (congrArg₂ List.append supOwnBN_03B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_03B0.highPanels) (congrArg₂ List.append supOwnBN_03B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_03B0.highPanels) (congrArg₂ List.append supOwnBN_03B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_03B0.highPanels) (congrArg₂ List.append supOwnBN_03B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnBN_03B0.highPanels)) = [])))))))))
    supOwnBN_03B0_fin

private theorem supOwnBN_03G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ⟨240658407, 250000000⟩ ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2395348489568463702⟩ Data.Finite15To19.supOwnBN_03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_03G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnBN_03B0] at hsc
  cases hsc with
  | head => exact supOwnBN_03B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_03Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_03Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_03_head supOwnBN_03_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnBN_03G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_03G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnBN_04_dbase :
    computeStripDBaseHi supOwnBN_04Strip.rhoLo supOwnBN_04Strip.rhoHi supOwnBN_04Strip.R
      supOwnBN_04Strip.bRhoHiHi supOwnBN_04Strip.bRhoLoHi supOwnBN_04Strip.sRhoLo = some ⟨false, 2399289911988051349⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_04Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_04G0_head :
    checkSupportHGroupHeader ⟨28, 25⟩ Data.Finite15To19.supOwnBN_04G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_04B0_bds :
    computeSubcellBounds ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ⟨961052267, 1000000000⟩ ⟨false, 2399289911988051349⟩ ⟨17857, 20000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_04B0 =
      some (⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩, ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩, ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩, ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_04B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 61810677912328⟩, ⟨false, 27018305742328046⟩), (⟨false, 66847531985529⟩, ⟨false, 26991740530365354⟩), (⟨false, 71867102019439⟩, ⟨false, 26965220174825176⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_04B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4986935180847781⟩, ⟨false, 77478271957070788⟩), (⟨false, 5190906876842626⟩, ⟨false, 75602096130346809⟩), (⟨false, 5373290919826955⟩, ⟨false, 73796882650763254⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_04B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4526971447431125⟩, ⟨false, 14833749657270035⟩), (⟨false, 4405375009884898⟩, ⟨false, 13414102635862620⟩), (⟨false, 4263593308307475⟩, ⟨false, 12135170590305747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_04B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3255908163941809⟩, ⟨false, 5248583186974242⟩), (⟨false, 2911541665650175⟩, ⟨false, 4380727779231452⟩), (⟨false, 2590305109189976⟩, ⟨false, 3658916059538952⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_04B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1539346715112626⟩, ⟨false, 1389708034339800⟩), (⟨false, 1232518919003429⟩, ⟨false, 1045623315488856⟩), (⟨false, 982131132929317⟩, ⟨false, 787557681925374⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_04B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 264515972843343⟩, ⟨false, 166632282671082⟩, ⟨false, 105424130597206⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_04B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 862020020232⟩, ⟨false, 341752064551⟩, ⟨false, 136203951482⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_04B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 1151444765810⟩, ⟨false, 494630721114⟩, ⟨false, 215841910107⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_04B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11614007131498568⟩, ⟨false, 10729249693852650⟩, ⟨false, 9974580389844038⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ⟨961052267, 1000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨17857, 20000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_04B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 61810677912328⟩, ⟨false, 27018305742328046⟩), (⟨false, 66847531985529⟩, ⟨false, 26991740530365354⟩), (⟨false, 71867102019439⟩, ⟨false, 26965220174825176⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4986935180847781⟩, ⟨false, 77478271957070788⟩), (⟨false, 5190906876842626⟩, ⟨false, 75602096130346809⟩), (⟨false, 5373290919826955⟩, ⟨false, 73796882650763254⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4526971447431125⟩, ⟨false, 14833749657270035⟩), (⟨false, 4405375009884898⟩, ⟨false, 13414102635862620⟩), (⟨false, 4263593308307475⟩, ⟨false, 12135170590305747⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3255908163941809⟩, ⟨false, 5248583186974242⟩), (⟨false, 2911541665650175⟩, ⟨false, 4380727779231452⟩), (⟨false, 2590305109189976⟩, ⟨false, 3658916059538952⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1539346715112626⟩, ⟨false, 1389708034339800⟩), (⟨false, 1232518919003429⟩, ⟨false, 1045623315488856⟩), (⟨false, 982131132929317⟩, ⟨false, 787557681925374⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 264515972843343⟩, ⟨false, 166632282671082⟩, ⟨false, 105424130597206⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 862020020232⟩, ⟨false, 341752064551⟩, ⟨false, 136203951482⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 1151444765810⟩, ⟨false, 494630721114⟩, ⟨false, 215841910107⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11614007131498568⟩, ⟨false, 10729249693852650⟩, ⟨false, 9974580389844038⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_04B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ⟨961052267, 1000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2399289911988051349⟩ ⟨17857, 20000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_04B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_04B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_04B0.lowPanels) (congrArg₂ List.append supOwnBN_04B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_04B0.lowPanels) (congrArg₂ List.append supOwnBN_04B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_04B0.lowPanels) (congrArg₂ List.append supOwnBN_04B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_04B0.lowPanels) (congrArg₂ List.append supOwnBN_04B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_04B0.lowPanels) (congrArg₂ List.append supOwnBN_04B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnBN_04B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_04B0.highPanels) (congrArg₂ List.append supOwnBN_04B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_04B0.highPanels) (congrArg₂ List.append supOwnBN_04B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_04B0.highPanels) (congrArg₂ List.append supOwnBN_04B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_04B0.highPanels) (congrArg₂ List.append supOwnBN_04B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnBN_04B0.highPanels)) = [])))))))))
    supOwnBN_04B0_fin

private theorem supOwnBN_04G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ⟨961052267, 1000000000⟩ ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2399289911988051349⟩ Data.Finite15To19.supOwnBN_04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_04G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnBN_04B0] at hsc
  cases hsc with
  | head => exact supOwnBN_04B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_04Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_04Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_04_head supOwnBN_04_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnBN_04G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_04G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnBN_05_dbase :
    computeStripDBaseHi supOwnBN_05Strip.rhoLo supOwnBN_05Strip.rhoHi supOwnBN_05Strip.R
      supOwnBN_05Strip.bRhoHiHi supOwnBN_05Strip.bRhoLoHi supOwnBN_05Strip.sRhoLo = some ⟨false, 2407185033135407696⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_05Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_05G0_head :
    checkSupportHGroupHeader ⟨113, 100⟩ Data.Finite15To19.supOwnBN_06G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_05B0_bds :
    computeSubcellBounds ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ ⟨957900193, 1000000000⟩ ⟨false, 2407185033135407696⟩ ⟨17699, 20000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_06B0 =
      some (⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩, ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩, ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩, ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_06B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 61936215500652⟩, ⟨false, 27026648823207218⟩), (⟨false, 66986273217625⟩, ⟨false, 27000763802754797⟩), (⟨false, 72019455909720⟩, ⟨false, 26974921352808879⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_06B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5041353845985780⟩, ⟨false, 78082021360561180⟩), (⟨false, 5252599954749374⟩, ⟨false, 76231593414051657⟩), (⟨false, 5442273438476819⟩, ⟨false, 74449558454932269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_06B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4652436057761609⟩, ⟨false, 15310621724995940⟩), (⟨false, 4539902206477747⟩, ⟨false, 13880019984972463⟩), (⟨false, 4405749397239625⟩, ⟨false, 12587877014988656⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_06B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3422327305475280⟩, ⟨false, 5555588448621408⟩), (⟨false, 3075556633987092⟩, ⟨false, 4657891268254303⟩), (⟨false, 2749683025938598⟩, ⟨false, 3907836730822256⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_06B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1665067376821491⟩, ⟨false, 1519768630376941⟩), (⟨false, 1343435048200871⟩, ⟨false, 1151627972556918⟩), (⟨false, 1078650557516381⟩, ⟨false, 873538026576300⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_06B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 320845847198918⟩, ⟨false, 204847241719908⟩, ⟨false, 131340907034377⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_06B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 1333664642357⟩, ⟨false, 548066654692⟩, ⟨false, 226379818108⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_06B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 1107770141667⟩, ⟨false, 466602188268⟩, ⟨false, 199082078915⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_06B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10430122689013923⟩, ⟨false, 9586373679431599⟩, ⟨false, 8868187876111304⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ ⟨957900193, 1000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨17699, 20000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_06B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 61936215500652⟩, ⟨false, 27026648823207218⟩), (⟨false, 66986273217625⟩, ⟨false, 27000763802754797⟩), (⟨false, 72019455909720⟩, ⟨false, 26974921352808879⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5041353845985780⟩, ⟨false, 78082021360561180⟩), (⟨false, 5252599954749374⟩, ⟨false, 76231593414051657⟩), (⟨false, 5442273438476819⟩, ⟨false, 74449558454932269⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4652436057761609⟩, ⟨false, 15310621724995940⟩), (⟨false, 4539902206477747⟩, ⟨false, 13880019984972463⟩), (⟨false, 4405749397239625⟩, ⟨false, 12587877014988656⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3422327305475280⟩, ⟨false, 5555588448621408⟩), (⟨false, 3075556633987092⟩, ⟨false, 4657891268254303⟩), (⟨false, 2749683025938598⟩, ⟨false, 3907836730822256⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1665067376821491⟩, ⟨false, 1519768630376941⟩), (⟨false, 1343435048200871⟩, ⟨false, 1151627972556918⟩), (⟨false, 1078650557516381⟩, ⟨false, 873538026576300⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 320845847198918⟩, ⟨false, 204847241719908⟩, ⟨false, 131340907034377⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 1333664642357⟩, ⟨false, 548066654692⟩, ⟨false, 226379818108⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 1107770141667⟩, ⟨false, 466602188268⟩, ⟨false, 199082078915⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10430122689013923⟩, ⟨false, 9586373679431599⟩, ⟨false, 8868187876111304⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_05B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ ⟨957900193, 1000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2407185033135407696⟩ ⟨17699, 20000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_06B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_05B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_06B0.lowPanels) (congrArg₂ List.append supOwnBN_05B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_06B0.lowPanels) (congrArg₂ List.append supOwnBN_05B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_06B0.lowPanels) (congrArg₂ List.append supOwnBN_05B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_06B0.lowPanels) (congrArg₂ List.append supOwnBN_05B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_06B0.lowPanels) (congrArg₂ List.append supOwnBN_05B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnBN_06B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_06B0.highPanels) (congrArg₂ List.append supOwnBN_05B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_06B0.highPanels) (congrArg₂ List.append supOwnBN_05B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_06B0.highPanels) (congrArg₂ List.append supOwnBN_05B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_06B0.highPanels) (congrArg₂ List.append supOwnBN_05B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnBN_06B0.highPanels)) = [])))))))))
    supOwnBN_05B0_fin

private theorem supOwnBN_05G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨28, 25⟩ ⟨113, 100⟩ ⟨12, 5⟩ ⟨957900193, 1000000000⟩ ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2407185033135407696⟩ Data.Finite15To19.supOwnBN_06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_05G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnBN_06B0] at hsc
  cases hsc with
  | head => exact supOwnBN_05B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_05Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_05Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_05_head supOwnBN_05_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnBN_06G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_05G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnBN_06_dbase :
    computeStripDBaseHi supOwnBN_06Strip.rhoLo supOwnBN_06Strip.rhoHi supOwnBN_06Strip.R
      supOwnBN_06Strip.bRhoHiHi supOwnBN_06Strip.bRhoLoHi supOwnBN_06Strip.sRhoLo = some ⟨false, 2415096476192504762⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_06Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_06G0_head :
    checkSupportHGroupHeader ⟨57, 50⟩ Data.Finite15To19.supOwnBN_07G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_06B0_bds :
    computeSubcellBounds ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ ⟨238690569, 250000000⟩ ⟨false, 2415096476192504762⟩ ⟨87719, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_07B0 =
      some (⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩, ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩, ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩, ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_07B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 64356622203544⟩, ⟨false, 27026648823207218⟩), (⟨false, 69604033181828⟩, ⟨false, 27000763802754797⟩), (⟨false, 74833909970710⟩, ⟨false, 26974921352808879⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_07B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5229205259657529⟩, ⟨false, 78082021360561180⟩), (⟨false, 5448422990923798⟩, ⟨false, 76231593414051657⟩), (⟨false, 5645270483881291⟩, ⟨false, 74449558454932269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_07B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4813771570738838⟩, ⟨false, 15310621724995940⟩), (⟨false, 4697467331983294⟩, ⟨false, 13880019984972463⟩), (⟨false, 4558781974352975⟩, ⟨false, 12587877014988656⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_07B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3532817967122672⟩, ⟨false, 5555588448621408⟩), (⟨false, 3174973943417630⟩, ⟨false, 4657891268254303⟩), (⟨false, 2838661152920114⟩, ⟨false, 3907836730822256⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_07B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1712203788357843⟩, ⟨false, 1519768693874202⟩), (⟨false, 1381084539161621⟩, ⟨false, 1151628020733806⟩), (⟨false, 1108607048774130⟩, ⟨false, 873538063129254⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_07B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 331028354142408⟩, ⟨false, 211710792560674⟩, ⟨false, 135972243141925⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_07B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 1653280093309⟩, ⟨false, 687232588977⟩, ⟨false, 286951635200⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_07B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 1422753017549⟩, ⟨false, 610514590746⟩, ⟨false, 265067762761⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_07B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11097618428199674⟩, ⟨false, 10208360920731813⟩, ⟨false, 9450500083425459⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ ⟨238690569, 250000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨87719, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_07B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 64356622203544⟩, ⟨false, 27026648823207218⟩), (⟨false, 69604033181828⟩, ⟨false, 27000763802754797⟩), (⟨false, 74833909970710⟩, ⟨false, 26974921352808879⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5229205259657529⟩, ⟨false, 78082021360561180⟩), (⟨false, 5448422990923798⟩, ⟨false, 76231593414051657⟩), (⟨false, 5645270483881291⟩, ⟨false, 74449558454932269⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4813771570738838⟩, ⟨false, 15310621724995940⟩), (⟨false, 4697467331983294⟩, ⟨false, 13880019984972463⟩), (⟨false, 4558781974352975⟩, ⟨false, 12587877014988656⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3532817967122672⟩, ⟨false, 5555588448621408⟩), (⟨false, 3174973943417630⟩, ⟨false, 4657891268254303⟩), (⟨false, 2838661152920114⟩, ⟨false, 3907836730822256⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1712203788357843⟩, ⟨false, 1519768693874202⟩), (⟨false, 1381084539161621⟩, ⟨false, 1151628020733806⟩), (⟨false, 1108607048774130⟩, ⟨false, 873538063129254⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 331028354142408⟩, ⟨false, 211710792560674⟩, ⟨false, 135972243141925⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 1653280093309⟩, ⟨false, 687232588977⟩, ⟨false, 286951635200⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 1422753017549⟩, ⟨false, 610514590746⟩, ⟨false, 265067762761⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11097618428199674⟩, ⟨false, 10208360920731813⟩, ⟨false, 9450500083425459⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_06B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ ⟨238690569, 250000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2415096476192504762⟩ ⟨87719, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_07B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_06B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_07B0.lowPanels) (congrArg₂ List.append supOwnBN_06B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_07B0.lowPanels) (congrArg₂ List.append supOwnBN_06B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_07B0.lowPanels) (congrArg₂ List.append supOwnBN_06B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_07B0.lowPanels) (congrArg₂ List.append supOwnBN_06B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_07B0.lowPanels) (congrArg₂ List.append supOwnBN_06B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnBN_07B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_07B0.highPanels) (congrArg₂ List.append supOwnBN_06B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_07B0.highPanels) (congrArg₂ List.append supOwnBN_06B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_07B0.highPanels) (congrArg₂ List.append supOwnBN_06B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_07B0.highPanels) (congrArg₂ List.append supOwnBN_06B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnBN_07B0.highPanels)) = [])))))))))
    supOwnBN_06B0_fin

private theorem supOwnBN_06G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨113, 100⟩ ⟨57, 50⟩ ⟨12, 5⟩ ⟨238690569, 250000000⟩ ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2415096476192504762⟩ Data.Finite15To19.supOwnBN_07G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_06G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnBN_07B0] at hsc
  cases hsc with
  | head => exact supOwnBN_06B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_06Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_06Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_06_head supOwnBN_06_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnBN_07G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_06G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnBN_07_dbase :
    computeStripDBaseHi supOwnBN_07Strip.rhoLo supOwnBN_07Strip.rhoHi supOwnBN_07Strip.R
      supOwnBN_07Strip.bRhoHiHi supOwnBN_07Strip.bRhoLoHi supOwnBN_07Strip.sRhoLo = some ⟨false, 2423024181207424308⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_07Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_07G0_head :
    checkSupportHGroupHeader ⟨23, 20⟩ Data.Finite15To19.supOwnBN_08G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_07B0_bds :
    computeSubcellBounds ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ ⟨14869351, 15625000⟩ ⟨false, 2423024181207424308⟩ ⟨21739, 25000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_08B0 =
      some (⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩, ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩, ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩, ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_08B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 66701506455658⟩, ⟨false, 27026648823207218⟩), (⟨false, 72140112792901⟩, ⟨false, 27000763802754797⟩), (⟨false, 77560546341878⟩, ⟨false, 26974921352808879⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_08B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5411537808594968⟩, ⟨false, 78082021360561180⟩), (⟨false, 5638491100350606⟩, ⟨false, 76231593414051657⟩), (⟨false, 5842300113787660⟩, ⟨false, 74449558454932269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_08B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4970873434997338⟩, ⟨false, 15310621724995940⟩), (⟨false, 4850901247029156⟩, ⟨false, 13880019984972463⟩), (⟨false, 4707805154386518⟩, ⟨false, 12587877014988656⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_08B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3640822937430966⟩, ⟨false, 5555588448621408⟩), (⟨false, 3272157555589862⟩, ⟨false, 4657891268254303⟩), (⟨false, 2925641446228539⟩, ⟨false, 3907836730822256⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_08B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1764795887135152⟩, ⟨false, 1519768693874202⟩), (⟨false, 1423841761215106⟩, ⟨false, 1151628020733806⟩), (⟨false, 1143573266525022⟩, ⟨false, 873538063129254⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_08B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 341559408808231⟩, ⟨false, 218820755620776⟩, ⟨false, 140777350287361⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_08B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 2045131645740⟩, ⟨false, 860677579314⟩, ⟨false, 363624278977⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_08B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 1809143836761⟩, ⟨false, 790517639856⟩, ⟨false, 349167698470⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_08B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11852671880895775⟩, ⟨false, 10915900345474896⟩, ⟨false, 10115923129460780⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ ⟨14869351, 15625000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨21739, 25000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_08B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 66701506455658⟩, ⟨false, 27026648823207218⟩), (⟨false, 72140112792901⟩, ⟨false, 27000763802754797⟩), (⟨false, 77560546341878⟩, ⟨false, 26974921352808879⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5411537808594968⟩, ⟨false, 78082021360561180⟩), (⟨false, 5638491100350606⟩, ⟨false, 76231593414051657⟩), (⟨false, 5842300113787660⟩, ⟨false, 74449558454932269⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4970873434997338⟩, ⟨false, 15310621724995940⟩), (⟨false, 4850901247029156⟩, ⟨false, 13880019984972463⟩), (⟨false, 4707805154386518⟩, ⟨false, 12587877014988656⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3640822937430966⟩, ⟨false, 5555588448621408⟩), (⟨false, 3272157555589862⟩, ⟨false, 4657891268254303⟩), (⟨false, 2925641446228539⟩, ⟨false, 3907836730822256⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1764795887135152⟩, ⟨false, 1519768693874202⟩), (⟨false, 1423841761215106⟩, ⟨false, 1151628020733806⟩), (⟨false, 1143573266525022⟩, ⟨false, 873538063129254⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 341559408808231⟩, ⟨false, 218820755620776⟩, ⟨false, 140777350287361⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 2045131645740⟩, ⟨false, 860677579314⟩, ⟨false, 363624278977⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 1809143836761⟩, ⟨false, 790517639856⟩, ⟨false, 349167698470⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11852671880895775⟩, ⟨false, 10915900345474896⟩, ⟨false, 10115923129460780⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_07B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ ⟨14869351, 15625000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2423024181207424308⟩ ⟨21739, 25000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_08B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_07B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_08B0.lowPanels) (congrArg₂ List.append supOwnBN_07B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_08B0.lowPanels) (congrArg₂ List.append supOwnBN_07B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_08B0.lowPanels) (congrArg₂ List.append supOwnBN_07B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_08B0.lowPanels) (congrArg₂ List.append supOwnBN_07B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_08B0.lowPanels) (congrArg₂ List.append supOwnBN_07B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnBN_08B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_08B0.highPanels) (congrArg₂ List.append supOwnBN_07B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_08B0.highPanels) (congrArg₂ List.append supOwnBN_07B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_08B0.highPanels) (congrArg₂ List.append supOwnBN_07B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_08B0.highPanels) (congrArg₂ List.append supOwnBN_07B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnBN_08B0.highPanels)) = [])))))))))
    supOwnBN_07B0_fin

private theorem supOwnBN_07G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨57, 50⟩ ⟨23, 20⟩ ⟨12, 5⟩ ⟨14869351, 15625000⟩ ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2423024181207424308⟩ Data.Finite15To19.supOwnBN_08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_07G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnBN_08B0] at hsc
  cases hsc with
  | head => exact supOwnBN_07B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_07Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_07Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_07_head supOwnBN_07_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnBN_08G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_07G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen.Data.Finite12To14
