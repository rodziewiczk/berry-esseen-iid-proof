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

private theorem supOwnB0_21_dbase :
    computeStripDBaseHi supOwnB0_21Strip.rhoLo supOwnB0_21Strip.rhoHi supOwnB0_21Strip.R
      supOwnB0_21Strip.bRhoHiHi supOwnB0_21Strip.bRhoLoHi supOwnB0_21Strip.sRhoLo = some ⟨false, 2367873827087653869⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_21Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_21G0_head :
    checkSupportHGroupHeader ⟨27, 25⟩ Data.Finite15To19.supOwnB0_37G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_21B0_bds :
    computeSubcellBounds ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ⟨973803157, 1000000000⟩ ⟨false, 2367873827087653869⟩ ⟨5787, 6250⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_37B0 =
      some (⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩, ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩, ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩, ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_37B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 53222785391231⟩, ⟨false, 27005592439189021⟩), (⟨false, 57555920220383⟩, ⟨false, 26977991505953267⟩), (⟨false, 61873589725865⟩, ⟨false, 26950439026709906⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_37B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4283464962878875⟩, ⟨false, 76571717539669193⟩), (⟨false, 4451672612436747⟩, ⟨false, 74657943261525620⟩), (⟨false, 4601002772443528⟩, ⟨false, 72819086894175530⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_37B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4286994502636569⟩, ⟨false, 15127874235777658⟩), (⟨false, 4133904486702368⟩, ⟨false, 13583616914738080⟩), (⟨false, 3965283837995592⟩, ⟨false, 12203812579287151⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_37B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2708389320481227⟩, ⟨false, 4326874822431343⟩), (⟨false, 2358307201718377⟩, ⟨false, 3529059770830100⟩), (⟨false, 2043911413586408⟩, ⟨false, 2881242127517591⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_37B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 1006438070402198⟩, ⟨false, 844789209821699⟩), (⟨false, 766452200418503⟩, ⟨false, 606790551658917⟩), (⟨false, 581446047878108⟩, ⟨false, 436506176677412⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_37B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 65075733009568⟩, ⟨false, 37153145199714⟩, ⟨false, 21309063244269⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_37B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 95719818325⟩, ⟨false, 31993780703⟩, ⟨false, 10757938907⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_37B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 628678881244⟩, ⟨false, 266501862514⟩, ⟨false, 115290543558⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_37B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11752273645472034⟩, ⟨false, 10924859681434628⟩, ⟨false, 10217036899921886⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ⟨973803157, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨5787, 6250⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_37B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 53222785391231⟩, ⟨false, 27005592439189021⟩), (⟨false, 57555920220383⟩, ⟨false, 26977991505953267⟩), (⟨false, 61873589725865⟩, ⟨false, 26950439026709906⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4283464962878875⟩, ⟨false, 76571717539669193⟩), (⟨false, 4451672612436747⟩, ⟨false, 74657943261525620⟩), (⟨false, 4601002772443528⟩, ⟨false, 72819086894175530⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4286994502636569⟩, ⟨false, 15127874235777658⟩), (⟨false, 4133904486702368⟩, ⟨false, 13583616914738080⟩), (⟨false, 3965283837995592⟩, ⟨false, 12203812579287151⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2708389320481227⟩, ⟨false, 4326874822431343⟩), (⟨false, 2358307201718377⟩, ⟨false, 3529059770830100⟩), (⟨false, 2043911413586408⟩, ⟨false, 2881242127517591⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 1006438070402198⟩, ⟨false, 844789209821699⟩), (⟨false, 766452200418503⟩, ⟨false, 606790551658917⟩), (⟨false, 581446047878108⟩, ⟨false, 436506176677412⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 65075733009568⟩, ⟨false, 37153145199714⟩, ⟨false, 21309063244269⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 95719818325⟩, ⟨false, 31993780703⟩, ⟨false, 10757938907⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 628678881244⟩, ⟨false, 266501862514⟩, ⟨false, 115290543558⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11752273645472034⟩, ⟨false, 10924859681434628⟩, ⟨false, 10217036899921886⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_21B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ⟨973803157, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2367873827087653869⟩ ⟨5787, 6250⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_37B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_21B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_37B0.lowPanels) (congrArg₂ List.append supOwnB0_21B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_37B0.lowPanels) (congrArg₂ List.append supOwnB0_21B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_37B0.lowPanels) (congrArg₂ List.append supOwnB0_21B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_37B0.lowPanels) (congrArg₂ List.append supOwnB0_21B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_37B0.lowPanels) (congrArg₂ List.append supOwnB0_21B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_37B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_37B0.highPanels) (congrArg₂ List.append supOwnB0_21B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_37B0.highPanels) (congrArg₂ List.append supOwnB0_21B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_37B0.highPanels) (congrArg₂ List.append supOwnB0_21B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_37B0.highPanels) (congrArg₂ List.append supOwnB0_21B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1511644795611663082⟩, ⟨false, 1511644795611663082⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_37B0.highPanels)) = [])))))))))
    supOwnB0_21B0_fin

private theorem supOwnB0_21G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨43, 40⟩ ⟨27, 25⟩ ⟨23, 10⟩ ⟨973803157, 1000000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2367873827087653869⟩ Data.Finite15To19.supOwnB0_37G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_21G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_37B0] at hsc
  cases hsc with
  | head => exact supOwnB0_21B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_21Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_21Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_21_head supOwnB0_21_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_37G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_21G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_22_dbase :
    computeStripDBaseHi supOwnB0_22Strip.rhoLo supOwnB0_22Strip.rhoHi supOwnB0_22Strip.R
      supOwnB0_22Strip.bRhoHiHi supOwnB0_22Strip.bRhoLoHi supOwnB0_22Strip.sRhoLo = some ⟨false, 2371786374588158637⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_22Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_22G0_head :
    checkSupportHGroupHeader ⟨217, 200⟩ Data.Finite15To19.supOwnB0_38G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_22B0_bds :
    computeSubcellBounds ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ⟨972196751, 1000000000⟩ ⟨false, 2371786374588158637⟩ ⟨18433, 20000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_38B0 =
      some (⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩, ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩, ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩, ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_38B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 54891648547280⟩, ⟨false, 27005592439189021⟩), (⟨false, 59360656118174⟩, ⟨false, 26977991505953267⟩), (⟨false, 63813713765023⟩, ⟨false, 26950439026709906⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_38B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4407159961765363⟩, ⟨false, 76571717539669193⟩), (⟨false, 4580334496616260⟩, ⟨false, 74657943261525620⟩), (⟨false, 4734093361341733⟩, ⟨false, 72819086894175530⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_38B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4395653970016273⟩, ⟨false, 15127874235777658⟩), (⟨false, 4238821021650597⟩, ⟨false, 13583616914738080⟩), (⟨false, 4066049391516246⟩, ⟨false, 12203812579287151⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_38B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2766742424327896⟩, ⟨false, 4326874822431343⟩), (⟨false, 2409375043569137⟩, ⟨false, 3529059770830100⟩), (⟨false, 2088374905210222⟩, ⟨false, 2881242127517591⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_38B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 1028681089871734⟩, ⟨false, 844789209821699⟩), (⟨false, 783482132371414⟩, ⟨false, 606790551658917⟩), (⟨false, 594422983841009⟩, ⟨false, 436506176677412⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_38B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 66675648766641⟩, ⟨false, 38118608039345⟩, ⟨false, 21892678001018⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_38B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 116275205794⟩, ⟨false, 39257664113⟩, ⟨false, 13325686802⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_38B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 729024580592⟩, ⟨false, 311456795023⟩, ⟨false, 135634761746⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_38B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 12057224836766759⟩, ⟨false, 11209972252339535⟩, ⟨false, 10485599197525520⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ⟨972196751, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨18433, 20000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_38B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 54891648547280⟩, ⟨false, 27005592439189021⟩), (⟨false, 59360656118174⟩, ⟨false, 26977991505953267⟩), (⟨false, 63813713765023⟩, ⟨false, 26950439026709906⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4407159961765363⟩, ⟨false, 76571717539669193⟩), (⟨false, 4580334496616260⟩, ⟨false, 74657943261525620⟩), (⟨false, 4734093361341733⟩, ⟨false, 72819086894175530⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4395653970016273⟩, ⟨false, 15127874235777658⟩), (⟨false, 4238821021650597⟩, ⟨false, 13583616914738080⟩), (⟨false, 4066049391516246⟩, ⟨false, 12203812579287151⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2766742424327896⟩, ⟨false, 4326874822431343⟩), (⟨false, 2409375043569137⟩, ⟨false, 3529059770830100⟩), (⟨false, 2088374905210222⟩, ⟨false, 2881242127517591⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 1028681089871734⟩, ⟨false, 844789209821699⟩), (⟨false, 783482132371414⟩, ⟨false, 606790551658917⟩), (⟨false, 594422983841009⟩, ⟨false, 436506176677412⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 66675648766641⟩, ⟨false, 38118608039345⟩, ⟨false, 21892678001018⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 116275205794⟩, ⟨false, 39257664113⟩, ⟨false, 13325686802⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 729024580592⟩, ⟨false, 311456795023⟩, ⟨false, 135634761746⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 12057224836766759⟩, ⟨false, 11209972252339535⟩, ⟨false, 10485599197525520⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_22B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ⟨972196751, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2371786374588158637⟩ ⟨18433, 20000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_38B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_22B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_38B0.lowPanels) (congrArg₂ List.append supOwnB0_22B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_38B0.lowPanels) (congrArg₂ List.append supOwnB0_22B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_38B0.lowPanels) (congrArg₂ List.append supOwnB0_22B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_38B0.lowPanels) (congrArg₂ List.append supOwnB0_22B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_38B0.lowPanels) (congrArg₂ List.append supOwnB0_22B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_38B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_38B0.highPanels) (congrArg₂ List.append supOwnB0_22B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_38B0.highPanels) (congrArg₂ List.append supOwnB0_22B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_38B0.highPanels) (congrArg₂ List.append supOwnB0_22B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_38B0.highPanels) (congrArg₂ List.append supOwnB0_22B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1534065001299464085⟩, ⟨false, 1534065001299464085⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_38B0.highPanels)) = [])))))))))
    supOwnB0_22B0_fin

private theorem supOwnB0_22G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨27, 25⟩ ⟨217, 200⟩ ⟨23, 10⟩ ⟨972196751, 1000000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2371786374588158637⟩ Data.Finite15To19.supOwnB0_38G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_22G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_38B0] at hsc
  cases hsc with
  | head => exact supOwnB0_22B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_22Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_22Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_22_head supOwnB0_22_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_38G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_22G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_23_dbase :
    computeStripDBaseHi supOwnB0_23Strip.rhoLo supOwnB0_23Strip.rhoHi supOwnB0_23Strip.R
      supOwnB0_23Strip.bRhoHiHi supOwnB0_23Strip.bRhoLoHi supOwnB0_23Strip.sRhoLo = some ⟨false, 2375703069147315476⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_23Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_23G0_head :
    checkSupportHGroupHeader ⟨109, 100⟩ Data.Finite15To19.supOwnB0_39G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_23B0_bds :
    computeSubcellBounds ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ⟨485296971, 500000000⟩ ⟨false, 2375703069147315476⟩ ⟨91743, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_39B0 =
      some (⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩, ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩, ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩, ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_39B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 56515584794280⟩, ⟨false, 27005592439189021⟩), (⟨false, 61116807281655⟩, ⟨false, 26977991505953267⟩), (⟨false, 65701608284139⟩, ⟨false, 26950439026709906⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_39B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4527810219391978⟩, ⟨false, 76571717539669193⟩), (⟨false, 4705827093144928⟩, ⟨false, 74657943261525620⟩), (⟨false, 4863903176818074⟩, ⟨false, 72819086894175530⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_39B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4502040159515279⟩, ⟨false, 15127874235777658⟩), (⟨false, 4341541967774392⟩, ⟨false, 13583616914738080⟩), (⟨false, 4164705447806839⟩, ⟨false, 12203812579287151⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_39B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2825000364017586⟩, ⟨false, 4326874822431343⟩), (⟨false, 2460293548788821⟩, ⟨false, 3529059770830100⟩), (⟨false, 2132652802230274⟩, ⟨false, 2881242127517591⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_39B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 1050485650538061⟩, ⟨false, 844789209821699⟩), (⟨false, 800188411810469⟩, ⟨false, 606790551658917⟩), (⟨false, 607163545061431⟩, ⟨false, 436506176677412⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_39B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 68316352995964⟩, ⟨false, 39109911912570⟩, ⟨false, 22492651465980⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_39B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 141343873640⟩, ⟨false, 48239275663⟩, ⟨false, 16541296715⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_39B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 842476048986⟩, ⟨false, 362930620664⟩, ⟨false, 159198399271⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_39B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 12378078271088368⟩, ⟨false, 11509811224010161⟩, ⟨false, 10767360922907163⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ⟨485296971, 500000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨91743, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_39B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 56515584794280⟩, ⟨false, 27005592439189021⟩), (⟨false, 61116807281655⟩, ⟨false, 26977991505953267⟩), (⟨false, 65701608284139⟩, ⟨false, 26950439026709906⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4527810219391978⟩, ⟨false, 76571717539669193⟩), (⟨false, 4705827093144928⟩, ⟨false, 74657943261525620⟩), (⟨false, 4863903176818074⟩, ⟨false, 72819086894175530⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4502040159515279⟩, ⟨false, 15127874235777658⟩), (⟨false, 4341541967774392⟩, ⟨false, 13583616914738080⟩), (⟨false, 4164705447806839⟩, ⟨false, 12203812579287151⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2825000364017586⟩, ⟨false, 4326874822431343⟩), (⟨false, 2460293548788821⟩, ⟨false, 3529059770830100⟩), (⟨false, 2132652802230274⟩, ⟨false, 2881242127517591⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 1050485650538061⟩, ⟨false, 844789209821699⟩), (⟨false, 800188411810469⟩, ⟨false, 606790551658917⟩), (⟨false, 607163545061431⟩, ⟨false, 436506176677412⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 68316352995964⟩, ⟨false, 39109911912570⟩, ⟨false, 22492651465980⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 141343873640⟩, ⟨false, 48239275663⟩, ⟨false, 16541296715⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 842476048986⟩, ⟨false, 362930620664⟩, ⟨false, 159198399271⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 12378078271088368⟩, ⟨false, 11509811224010161⟩, ⟨false, 10767360922907163⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_23B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ⟨485296971, 500000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2375703069147315476⟩ ⟨91743, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_39B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_23B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_39B0.lowPanels) (congrArg₂ List.append supOwnB0_23B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_39B0.lowPanels) (congrArg₂ List.append supOwnB0_23B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_39B0.lowPanels) (congrArg₂ List.append supOwnB0_23B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_39B0.lowPanels) (congrArg₂ List.append supOwnB0_23B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_39B0.lowPanels) (congrArg₂ List.append supOwnB0_23B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_39B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_39B0.highPanels) (congrArg₂ List.append supOwnB0_23B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_39B0.highPanels) (congrArg₂ List.append supOwnB0_23B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_39B0.highPanels) (congrArg₂ List.append supOwnB0_23B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_39B0.highPanels) (congrArg₂ List.append supOwnB0_23B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1556485206987265092⟩, ⟨false, 1556485206987265092⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_39B0.highPanels)) = [])))))))))
    supOwnB0_23B0_fin

private theorem supOwnB0_23G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨217, 200⟩ ⟨109, 100⟩ ⟨23, 10⟩ ⟨485296971, 500000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2375703069147315476⟩ Data.Finite15To19.supOwnB0_39G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_23G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_39B0] at hsc
  cases hsc with
  | head => exact supOwnB0_23B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_23Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_23Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_23_head supOwnB0_23_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_39G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_23G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_24_dbase :
    computeStripDBaseHi supOwnB0_24Strip.rhoLo supOwnB0_24Strip.rhoHi supOwnB0_24Strip.R
      supOwnB0_24Strip.bRhoHiHi supOwnB0_24Strip.bRhoLoHi supOwnB0_24Strip.sRhoLo = some ⟨false, 2383548870618547751⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_24Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_24G0_head :
    checkSupportHGroupHeader ⟨11, 10⟩ Data.Finite15To19.supOwnB0_41G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_24B0_bds :
    computeSubcellBounds ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ ⟨96739909, 100000000⟩ ⟨false, 2383548870618547751⟩ ⟨90909, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_41B0 =
      some (⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩, ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩, ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩, ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_41B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 59644237942605⟩, ⟨false, 27005592439189021⟩), (⟨false, 64500183239679⟩, ⟨false, 26977991505953267⟩), (⟨false, 69338798455329⟩, ⟨false, 26950439026709906⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_41B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4762398374108396⟩, ⟨false, 76571717539669193⟩), (⟨false, 4949800879427870⟩, ⟨false, 74657943261525620⟩), (⟨false, 5116239828659373⟩, ⟨false, 72819086894175530⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_41B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4711763085654508⟩, ⟨false, 15127874235777658⟩), (⟨false, 4543966495414771⟩, ⟨false, 13583616914738080⟩), (⟨false, 4359050623232920⟩, ⟨false, 12203812579287151⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_41B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2942692134518744⟩, ⟨false, 4326874822431343⟩), (⟨false, 2562851151689160⟩, ⟨false, 3529059770830100⟩), (⟨false, 2221586434623906⟩, ⟨false, 2881242127517591⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_41B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 1093796220040615⟩, ⟨false, 844789209821699⟩), (⟨false, 833444028032997⟩, ⟨false, 606790551658917⟩), (⟨false, 632582883177132⟩, ⟨false, 436506176677412⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_41B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 71724704750006⟩, ⟨false, 41173071998341⟩, ⟨false, 23743668065690⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_41B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 208976269663⟩, ⟨false, 73038705693⟩, ⟨false, 25616737798⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_41B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 1113847451562⟩, ⟨false, 488116200563⟩, ⟨false, 217402604734⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_41B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 13077581557590140⟩, ⟨false, 12163317308284181⟩, ⟨false, 11380690352735155⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ ⟨96739909, 100000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨90909, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_41B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 59644237942605⟩, ⟨false, 27005592439189021⟩), (⟨false, 64500183239679⟩, ⟨false, 26977991505953267⟩), (⟨false, 69338798455329⟩, ⟨false, 26950439026709906⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4762398374108396⟩, ⟨false, 76571717539669193⟩), (⟨false, 4949800879427870⟩, ⟨false, 74657943261525620⟩), (⟨false, 5116239828659373⟩, ⟨false, 72819086894175530⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4711763085654508⟩, ⟨false, 15127874235777658⟩), (⟨false, 4543966495414771⟩, ⟨false, 13583616914738080⟩), (⟨false, 4359050623232920⟩, ⟨false, 12203812579287151⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2942692134518744⟩, ⟨false, 4326874822431343⟩), (⟨false, 2562851151689160⟩, ⟨false, 3529059770830100⟩), (⟨false, 2221586434623906⟩, ⟨false, 2881242127517591⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 1093796220040615⟩, ⟨false, 844789209821699⟩), (⟨false, 833444028032997⟩, ⟨false, 606790551658917⟩), (⟨false, 632582883177132⟩, ⟨false, 436506176677412⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 71724704750006⟩, ⟨false, 41173071998341⟩, ⟨false, 23743668065690⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 208976269663⟩, ⟨false, 73038705693⟩, ⟨false, 25616737798⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 1113847451562⟩, ⟨false, 488116200563⟩, ⟨false, 217402604734⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 13077581557590140⟩, ⟨false, 12163317308284181⟩, ⟨false, 11380690352735155⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_24B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ ⟨96739909, 100000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2383548870618547751⟩ ⟨90909, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_41B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_24B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_41B0.lowPanels) (congrArg₂ List.append supOwnB0_24B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_41B0.lowPanels) (congrArg₂ List.append supOwnB0_24B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_41B0.lowPanels) (congrArg₂ List.append supOwnB0_24B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_41B0.lowPanels) (congrArg₂ List.append supOwnB0_24B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_41B0.lowPanels) (congrArg₂ List.append supOwnB0_24B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_41B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_41B0.highPanels) (congrArg₂ List.append supOwnB0_24B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_41B0.highPanels) (congrArg₂ List.append supOwnB0_24B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_41B0.highPanels) (congrArg₂ List.append supOwnB0_24B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_41B0.highPanels) (congrArg₂ List.append supOwnB0_24B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1601325618362867106⟩, ⟨false, 1601325618362867106⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_41B0.highPanels)) = [])))))))))
    supOwnB0_24B0_fin

private theorem supOwnB0_24G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨109, 100⟩ ⟨11, 10⟩ ⟨23, 10⟩ ⟨96739909, 100000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2383548870618547751⟩ Data.Finite15To19.supOwnB0_41G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_24G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_41B0] at hsc
  cases hsc with
  | head => exact supOwnB0_24B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_24Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_24Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_24_head supOwnB0_24_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_41G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_24G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnBN_00_dbase :
    computeStripDBaseHi supOwnBN_00Strip.rhoLo supOwnBN_00Strip.rhoHi supOwnBN_00Strip.R
      supOwnBN_00Strip.bRhoHiHi supOwnBN_00Strip.bRhoLoHi supOwnBN_00Strip.sRhoLo = some ⟨false, 2385512901224683131⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_00Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_00G0_head :
    checkSupportHGroupHeader ⟨441, 400⟩ Data.Finite15To19.supOwnBN_00G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_00B0_bds :
    computeSubcellBounds ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ⟨193320523, 200000000⟩ ⟨false, 2385512901224683131⟩ ⟨45351, 50000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_00B0 =
      some (⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩, ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩, ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩, ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_00B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 57001966056033⟩, ⟨false, 27018305742328046⟩), (⟨false, 61646961701020⟩, ⟨false, 26991740530365354⟩), (⟨false, 66276017333913⟩, ⟨false, 26965220174825176⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_00B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4619436260652753⟩, ⟨false, 77478271957070788⟩), (⟨false, 4808163107317747⟩, ⟨false, 75602096130346809⟩), (⟨false, 4976878492709440⟩, ⟨false, 73796882650763254⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_00B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4219845753842728⟩, ⟨false, 14833749657270035⟩), (⟨false, 4106269339589087⟩, ⟨false, 13414102635862620⟩), (⟨false, 3973899238672832⟩, ⟨false, 12135170590305747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_00B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3052798185270612⟩, ⟨false, 5248583186974242⟩), (⟨false, 2729738943705144⟩, ⟨false, 4380727779231452⟩), (⟨false, 2428428025537793⟩, ⟨false, 3658916059538952⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_00B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1446731075076708⟩, ⟨false, 1389708034339800⟩), (⟨false, 1157882263781845⟩, ⟨false, 1045623315488856⟩), (⟨false, 922312634980850⟩, ⟨false, 787557681925374⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_00B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 249726990540196⟩, ⟨false, 156819806412568⟩, ⟨false, 98904815623031⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_00B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 567889522360⟩, ⟨false, 220617918824⟩, ⟨false, 86244982915⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_00B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 709937077540⟩, ⟨false, 296058181623⟩, ⟨false, 125863073725⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_00B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10508338862575910⟩, ⟨false, 9699667694093569⟩, ⟨false, 9010036320294300⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ⟨193320523, 200000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨45351, 50000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_00B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 57001966056033⟩, ⟨false, 27018305742328046⟩), (⟨false, 61646961701020⟩, ⟨false, 26991740530365354⟩), (⟨false, 66276017333913⟩, ⟨false, 26965220174825176⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4619436260652753⟩, ⟨false, 77478271957070788⟩), (⟨false, 4808163107317747⟩, ⟨false, 75602096130346809⟩), (⟨false, 4976878492709440⟩, ⟨false, 73796882650763254⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4219845753842728⟩, ⟨false, 14833749657270035⟩), (⟨false, 4106269339589087⟩, ⟨false, 13414102635862620⟩), (⟨false, 3973899238672832⟩, ⟨false, 12135170590305747⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3052798185270612⟩, ⟨false, 5248583186974242⟩), (⟨false, 2729738943705144⟩, ⟨false, 4380727779231452⟩), (⟨false, 2428428025537793⟩, ⟨false, 3658916059538952⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1446731075076708⟩, ⟨false, 1389708034339800⟩), (⟨false, 1157882263781845⟩, ⟨false, 1045623315488856⟩), (⟨false, 922312634980850⟩, ⟨false, 787557681925374⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 249726990540196⟩, ⟨false, 156819806412568⟩, ⟨false, 98904815623031⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 567889522360⟩, ⟨false, 220617918824⟩, ⟨false, 86244982915⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 709937077540⟩, ⟨false, 296058181623⟩, ⟨false, 125863073725⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10508338862575910⟩, ⟨false, 9699667694093569⟩, ⟨false, 9010036320294300⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_00B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ⟨193320523, 200000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2385512901224683131⟩ ⟨45351, 50000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_00B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_00B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_00B0.lowPanels) (congrArg₂ List.append supOwnBN_00B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_00B0.lowPanels) (congrArg₂ List.append supOwnBN_00B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_00B0.lowPanels) (congrArg₂ List.append supOwnBN_00B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_00B0.lowPanels) (congrArg₂ List.append supOwnBN_00B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_00B0.lowPanels) (congrArg₂ List.append supOwnBN_00B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnBN_00B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_00B0.highPanels) (congrArg₂ List.append supOwnBN_00B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_00B0.highPanels) (congrArg₂ List.append supOwnBN_00B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_00B0.highPanels) (congrArg₂ List.append supOwnBN_00B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_00B0.highPanels) (congrArg₂ List.append supOwnBN_00B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnBN_00B0.highPanels)) = [])))))))))
    supOwnBN_00B0_fin

private theorem supOwnBN_00G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ⟨193320523, 200000000⟩ ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2385512901224683131⟩ Data.Finite15To19.supOwnBN_00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_00G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnBN_00B0] at hsc
  cases hsc with
  | head => exact supOwnBN_00B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_00Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_00Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_00_head supOwnBN_00_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnBN_00G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_00G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnBN_01_dbase :
    computeStripDBaseHi supOwnBN_01Strip.rhoLo supOwnBN_01Strip.rhoHi supOwnBN_01Strip.R
      supOwnBN_01Strip.bRhoHiHi supOwnBN_01Strip.bRhoLoHi supOwnBN_01Strip.sRhoLo = some ⟨false, 2387477962542643628⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_01Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_01G0_head :
    checkSupportHGroupHeader ⟨221, 200⟩ Data.Finite15To19.supOwnBN_01G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_01B0_bds :
    computeSubcellBounds ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ⟨482903517, 500000000⟩ ⟨false, 2387477962542643628⟩ ⟨90497, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_01B0 =
      some (⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩, ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩, ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩, ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_01B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 57710546820128⟩, ⟨false, 27018305742328046⟩), (⟨false, 62413284239879⟩, ⟨false, 26991740530365354⟩), (⟨false, 67099883607053⟩, ⟨false, 26965220174825176⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_01B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4673383830801937⟩, ⟨false, 77478271957070788⟩), (⟨false, 4864350872301001⟩, ⟨false, 75602096130346809⟩), (⟨false, 5035075237787080⟩, ⟨false, 73796882650763254⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_01B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4264676603493103⟩, ⟨false, 14833749657270035⟩), (⟨false, 4149933218554575⟩, ⟨false, 13414102635862620⟩), (⟨false, 4016192807870437⟩, ⟨false, 12135170590305747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_01B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3082301689497136⟩, ⟨false, 5248583186974242⟩), (⟨false, 2756154636534488⟩, ⟨false, 4380727779231452⟩), (⟨false, 2451955105775537⟩, ⟨false, 3658916059538952⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_01B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1460541448177439⟩, ⟨false, 1389708034339800⟩), (⟨false, 1168998530614081⟩, ⟨false, 1045623315488856⟩), (⟨false, 931211538292237⟩, ⟨false, 787557681925374⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_01B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 251784436671656⟩, ⟨false, 158183209576221⟩, ⟨false, 99809535747572⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_01B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 602477380079⟩, ⟨false, 234703928107⟩, ⟨false, 91996058201⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_01B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 763454376853⟩, ⟨false, 319623742747⟩, ⟨false, 136330785178⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_01B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10654091058079061⟩, ⟨false, 9835351338229541⟩, ⟨false, 9137229606451669⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ⟨482903517, 500000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨90497, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_01B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 57710546820128⟩, ⟨false, 27018305742328046⟩), (⟨false, 62413284239879⟩, ⟨false, 26991740530365354⟩), (⟨false, 67099883607053⟩, ⟨false, 26965220174825176⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4673383830801937⟩, ⟨false, 77478271957070788⟩), (⟨false, 4864350872301001⟩, ⟨false, 75602096130346809⟩), (⟨false, 5035075237787080⟩, ⟨false, 73796882650763254⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4264676603493103⟩, ⟨false, 14833749657270035⟩), (⟨false, 4149933218554575⟩, ⟨false, 13414102635862620⟩), (⟨false, 4016192807870437⟩, ⟨false, 12135170590305747⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3082301689497136⟩, ⟨false, 5248583186974242⟩), (⟨false, 2756154636534488⟩, ⟨false, 4380727779231452⟩), (⟨false, 2451955105775537⟩, ⟨false, 3658916059538952⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1460541448177439⟩, ⟨false, 1389708034339800⟩), (⟨false, 1168998530614081⟩, ⟨false, 1045623315488856⟩), (⟨false, 931211538292237⟩, ⟨false, 787557681925374⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 251784436671656⟩, ⟨false, 158183209576221⟩, ⟨false, 99809535747572⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 602477380079⟩, ⟨false, 234703928107⟩, ⟨false, 91996058201⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 763454376853⟩, ⟨false, 319623742747⟩, ⟨false, 136330785178⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10654091058079061⟩, ⟨false, 9835351338229541⟩, ⟨false, 9137229606451669⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_01B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ⟨482903517, 500000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2387477962542643628⟩ ⟨90497, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_01B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_01B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_01B0.lowPanels) (congrArg₂ List.append supOwnBN_01B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_01B0.lowPanels) (congrArg₂ List.append supOwnBN_01B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_01B0.lowPanels) (congrArg₂ List.append supOwnBN_01B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_01B0.lowPanels) (congrArg₂ List.append supOwnBN_01B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_01B0.lowPanels) (congrArg₂ List.append supOwnBN_01B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnBN_01B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_01B0.highPanels) (congrArg₂ List.append supOwnBN_01B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_01B0.highPanels) (congrArg₂ List.append supOwnBN_01B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_01B0.highPanels) (congrArg₂ List.append supOwnBN_01B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_01B0.highPanels) (congrArg₂ List.append supOwnBN_01B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnBN_01B0.highPanels)) = [])))))))))
    supOwnBN_01B0_fin

private theorem supOwnBN_01G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ⟨482903517, 500000000⟩ ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2387477962542643628⟩ Data.Finite15To19.supOwnBN_01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_01G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnBN_01B0] at hsc
  cases hsc with
  | head => exact supOwnBN_01B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_01Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_01Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_01_head supOwnBN_01_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnBN_01G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_01G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnBN_02_dbase :
    computeStripDBaseHi supOwnBN_02Strip.rhoLo supOwnBN_02Strip.rhoHi supOwnBN_02Strip.R
      supOwnBN_02Strip.bRhoHiHi supOwnBN_02Strip.bRhoLoHi supOwnBN_02Strip.sRhoLo = some ⟨false, 2391411171549432456⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_02Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_02G0_head :
    checkSupportHGroupHeader ⟨111, 100⟩ Data.Finite15To19.supOwnBN_02G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_02B0_bds :
    computeSubcellBounds ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ⟨964218549, 1000000000⟩ ⟨false, 2391411171549432456⟩ ⟨9009, 10000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_02B0 =
      some (⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩, ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩, ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩, ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_02B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 56829033114051⟩, ⟨false, 27026648823207218⟩), (⟨false, 61462665659515⟩, ⟨false, 27000763802754797⟩), (⟨false, 66080814101474⟩, ⟨false, 26974921352808879⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_02B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4645120328070776⟩, ⟨false, 78082021360561180⟩), (⟨false, 4839564130904186⟩, ⟨false, 76231593414051657⟩), (⟨false, 5014118050060284⟩, ⟨false, 74449558454932269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_02B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4312659779438296⟩, ⟨false, 15310621724995940⟩), (⟨false, 4208128383056517⟩, ⟨false, 13880019984972463⟩), (⟨false, 4083577287334841⟩, ⟨false, 12587877014988656⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_02B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3190594709664918⟩, ⟨false, 5555588448621408⟩), (⟨false, 2867152579086964⟩, ⟨false, 4657891268254303⟩), (⟨false, 2563249282597107⟩, ⟨false, 3907836730822256⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_02B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1554747185814621⟩, ⟨false, 1519768630376941⟩), (⟨false, 1253961508846155⟩, ⟨false, 1151627972556918⟩), (⟨false, 1006490136643594⟩, ⟨false, 873538026576300⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_02B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 301475807075773⟩, ⟨false, 191821959030574⟩, ⟨false, 122572155933857⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_02B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 872406950338⟩, ⟨false, 351058930856⟩, ⟨false, 142121411571⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_02B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 637906355963⟩, ⟨false, 259162345678⟩, ⟨false, 107035160355⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_02B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9288093403327606⟩, ⟨false, 8524427215202127⟩, ⟨false, 7874860099321939⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ⟨964218549, 1000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨9009, 10000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_02B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 56829033114051⟩, ⟨false, 27026648823207218⟩), (⟨false, 61462665659515⟩, ⟨false, 27000763802754797⟩), (⟨false, 66080814101474⟩, ⟨false, 26974921352808879⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4645120328070776⟩, ⟨false, 78082021360561180⟩), (⟨false, 4839564130904186⟩, ⟨false, 76231593414051657⟩), (⟨false, 5014118050060284⟩, ⟨false, 74449558454932269⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4312659779438296⟩, ⟨false, 15310621724995940⟩), (⟨false, 4208128383056517⟩, ⟨false, 13880019984972463⟩), (⟨false, 4083577287334841⟩, ⟨false, 12587877014988656⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 3190594709664918⟩, ⟨false, 5555588448621408⟩), (⟨false, 2867152579086964⟩, ⟨false, 4657891268254303⟩), (⟨false, 2563249282597107⟩, ⟨false, 3907836730822256⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1554747185814621⟩, ⟨false, 1519768630376941⟩), (⟨false, 1253961508846155⟩, ⟨false, 1151627972556918⟩), (⟨false, 1006490136643594⟩, ⟨false, 873538026576300⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 301475807075773⟩, ⟨false, 191821959030574⟩, ⟨false, 122572155933857⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 872406950338⟩, ⟨false, 351058930856⟩, ⟨false, 142121411571⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 637906355963⟩, ⟨false, 259162345678⟩, ⟨false, 107035160355⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9288093403327606⟩, ⟨false, 8524427215202127⟩, ⟨false, 7874860099321939⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_02B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ⟨964218549, 1000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2391411171549432456⟩ ⟨9009, 10000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnBN_02B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_02B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_02B0.lowPanels) (congrArg₂ List.append supOwnBN_02B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_02B0.lowPanels) (congrArg₂ List.append supOwnBN_02B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_02B0.lowPanels) (congrArg₂ List.append supOwnBN_02B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_02B0.lowPanels) (congrArg₂ List.append supOwnBN_02B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnBN_02B0.lowPanels) (congrArg₂ List.append supOwnBN_02B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnBN_02B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnBN_02B0.highPanels) (congrArg₂ List.append supOwnBN_02B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnBN_02B0.highPanels) (congrArg₂ List.append supOwnBN_02B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnBN_02B0.highPanels) (congrArg₂ List.append supOwnBN_02B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnBN_02B0.highPanels) (congrArg₂ List.append supOwnBN_02B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ Data.Finite15To19.supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnBN_02B0.highPanels)) = [])))))))))
    supOwnBN_02B0_fin

private theorem supOwnBN_02G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ⟨964218549, 1000000000⟩ ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2391411171549432456⟩ Data.Finite15To19.supOwnBN_02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_02G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnBN_02B0] at hsc
  cases hsc with
  | head => exact supOwnBN_02B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_02Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨519, 1250⟩ supOwnBN_02Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_02_head supOwnBN_02_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnBN_02G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_02G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen.Data.Finite12To14
