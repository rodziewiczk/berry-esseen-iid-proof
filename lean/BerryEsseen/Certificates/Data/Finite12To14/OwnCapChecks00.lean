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

private theorem supOwnB0_00_dbase :
    computeStripDBaseHi supOwnB0_00Strip.rhoLo supOwnB0_00Strip.rhoHi supOwnB0_00Strip.R
      supOwnB0_00Strip.bRhoHiHi supOwnB0_00Strip.bRhoLoHi supOwnB0_00Strip.sRhoLo = some ⟨false, 2309688215722036140⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_00Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_00G0_head :
    checkSupportHGroupHeader ⟨201, 200⟩ Data.Finite15To19.supOwnB0_00G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_00B0_bds :
    computeSubcellBounds ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ ⟨62395949, 62500000⟩ ⟨false, 2309688215722036140⟩ ⟨49751, 50000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_00B0 =
      some (⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩, ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩, ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩, ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_00B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 14127613226090⟩, ⟨false, 26996984705428163⟩), (⟨false, 15276531411250⟩, ⟨false, 26968683045465520⟩), (⟨false, 16421233941737⟩, ⟨false, 26940432353575006⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_00B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 1641229081091383⟩, ⟨false, 75966986292908316⟩), (⟨false, 1699464234469368⟩, ⟨false, 74028844625846476⟩), (⟨false, 1750093040028219⟩, ⟨false, 72168295641400600⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_00B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2139406434689355⟩, ⟨false, 14627731582875336⟩), (⟨false, 2053744786192260⟩, ⟨false, 13100295294259179⟩), (⟨false, 1961221418549613⟩, ⟨false, 11739225174242244⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_00B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1532053423378870⟩, ⟨false, 4060120783469338⟩), (⟨false, 1325356655573667⟩, ⟨false, 3295117144622505⟩), (⟨false, 1141350517709167⟩, ⟨false, 2677062997627790⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_00B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 562302258297144⟩, ⟨false, 761878132846449⟩), (⟨false, 422205824465656⟩, ⟨false, 542832419129945⟩), (⟨false, 315892707654158⟩, ⟨false, 387378008979365⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_00B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 36052564150854⟩, ⟨false, 19832656968345⟩, ⟨false, 10960199527218⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_00B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 2903689337⟩, ⟨false, 798565165⟩, ⟨false, 220909870⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_00B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 70149461250⟩, ⟨false, 25663652234⟩, ⟨false, 9442555876⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_00B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9555379440283642⟩, ⟨false, 8865978495699879⟩, ⟨false, 8271167349203094⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ ⟨62395949, 62500000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨49751, 50000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_00B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 14127613226090⟩, ⟨false, 26996984705428163⟩), (⟨false, 15276531411250⟩, ⟨false, 26968683045465520⟩), (⟨false, 16421233941737⟩, ⟨false, 26940432353575006⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 1641229081091383⟩, ⟨false, 75966986292908316⟩), (⟨false, 1699464234469368⟩, ⟨false, 74028844625846476⟩), (⟨false, 1750093040028219⟩, ⟨false, 72168295641400600⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2139406434689355⟩, ⟨false, 14627731582875336⟩), (⟨false, 2053744786192260⟩, ⟨false, 13100295294259179⟩), (⟨false, 1961221418549613⟩, ⟨false, 11739225174242244⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1532053423378870⟩, ⟨false, 4060120783469338⟩), (⟨false, 1325356655573667⟩, ⟨false, 3295117144622505⟩), (⟨false, 1141350517709167⟩, ⟨false, 2677062997627790⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 562302258297144⟩, ⟨false, 761878132846449⟩), (⟨false, 422205824465656⟩, ⟨false, 542832419129945⟩), (⟨false, 315892707654158⟩, ⟨false, 387378008979365⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 36052564150854⟩, ⟨false, 19832656968345⟩, ⟨false, 10960199527218⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 2903689337⟩, ⟨false, 798565165⟩, ⟨false, 220909870⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 70149461250⟩, ⟨false, 25663652234⟩, ⟨false, 9442555876⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9555379440283642⟩, ⟨false, 8865978495699879⟩, ⟨false, 8271167349203094⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_00B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ ⟨62395949, 62500000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2309688215722036140⟩ ⟨49751, 50000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_00B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_00B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_00B0.lowPanels) (congrArg₂ List.append supOwnB0_00B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_00B0.lowPanels) (congrArg₂ List.append supOwnB0_00B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_00B0.lowPanels) (congrArg₂ List.append supOwnB0_00B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_00B0.lowPanels) (congrArg₂ List.append supOwnB0_00B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_00B0.lowPanels) (congrArg₂ List.append supOwnB0_00B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_00B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_00B0.highPanels) (congrArg₂ List.append supOwnB0_00B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_00B0.highPanels) (congrArg₂ List.append supOwnB0_00B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_00B0.highPanels) (congrArg₂ List.append supOwnB0_00B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_00B0.highPanels) (congrArg₂ List.append supOwnB0_00B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_00B0.highPanels)) = [])))))))))
    supOwnB0_00B0_fin

private theorem supOwnB0_00G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨1, 1⟩ ⟨201, 200⟩ ⟨23, 10⟩ ⟨62395949, 62500000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2309688215722036140⟩ Data.Finite15To19.supOwnB0_00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_00G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_00B0] at hsc
  cases hsc with
  | head => exact supOwnB0_00B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_00Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_00Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_00_head supOwnB0_00_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_00G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_00G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_01_dbase :
    computeStripDBaseHi supOwnB0_01Strip.rhoLo supOwnB0_01Strip.rhoHi supOwnB0_01Strip.R
      supOwnB0_01Strip.bRhoHiHi supOwnB0_01Strip.bRhoLoHi supOwnB0_01Strip.sRhoLo = some ⟨false, 2313537683428259354⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_01Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_01G0_head :
    checkSupportHGroupHeader ⟨101, 100⟩ Data.Finite15To19.supOwnB0_02G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_01B0_bds :
    computeSubcellBounds ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ ⟨199334813, 200000000⟩ ⟨false, 2313537683428259354⟩ ⟨99009, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_02B0 =
      some (⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩, ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩, ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩, ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_02B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 19655182689126⟩, ⟨false, 26996984705428163⟩), (⟨false, 21253947158363⟩, ⟨false, 26968683045465520⟩), (⟨false, 22846970314087⟩, ⟨false, 26940432353575006⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_02B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 1952444629839068⟩, ⟨false, 75966986292908316⟩), (⟨false, 2023559704561773⟩, ⟨false, 74028844625846476⟩), (⟨false, 2085749247466566⟩, ⟨false, 72168295641400600⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_02B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2350101097537397⟩, ⟨false, 14627731582875336⟩), (⟨false, 2256770355171562⟩, ⟨false, 13100295294259179⟩), (⟨false, 2155831696275729⟩, ⟨false, 11739225174242244⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_02B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1631059495743745⟩, ⟨false, 4060120783469338⟩), (⟨false, 1411291762496265⟩, ⟨false, 3295117144622505⟩), (⟨false, 1215593129604338⟩, ⟨false, 2677062997627790⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_02B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 591495270918706⟩, ⟨false, 761878132846449⟩), (⟨false, 444319234577636⟩, ⟨false, 542832419129945⟩), (⟨false, 332577750408831⟩, ⟨false, 387378008979365⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_02B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 36988304932484⟩, ⟨false, 20377976292342⟩, ⟨false, 11278535599840⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_02B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 3635657092⟩, ⟨false, 1013963045⟩, ⟨false, 284455912⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_02B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 103894045043⟩, ⟨false, 41400832287⟩, ⟨false, 17081586448⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_02B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9782868479348158⟩, ⟨false, 9084175618524790⟩, ⟨false, 8481236839724888⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ ⟨199334813, 200000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨99009, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_02B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 19655182689126⟩, ⟨false, 26996984705428163⟩), (⟨false, 21253947158363⟩, ⟨false, 26968683045465520⟩), (⟨false, 22846970314087⟩, ⟨false, 26940432353575006⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 1952444629839068⟩, ⟨false, 75966986292908316⟩), (⟨false, 2023559704561773⟩, ⟨false, 74028844625846476⟩), (⟨false, 2085749247466566⟩, ⟨false, 72168295641400600⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2350101097537397⟩, ⟨false, 14627731582875336⟩), (⟨false, 2256770355171562⟩, ⟨false, 13100295294259179⟩), (⟨false, 2155831696275729⟩, ⟨false, 11739225174242244⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1631059495743745⟩, ⟨false, 4060120783469338⟩), (⟨false, 1411291762496265⟩, ⟨false, 3295117144622505⟩), (⟨false, 1215593129604338⟩, ⟨false, 2677062997627790⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 591495270918706⟩, ⟨false, 761878132846449⟩), (⟨false, 444319234577636⟩, ⟨false, 542832419129945⟩), (⟨false, 332577750408831⟩, ⟨false, 387378008979365⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 36988304932484⟩, ⟨false, 20377976292342⟩, ⟨false, 11278535599840⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 3635657092⟩, ⟨false, 1013963045⟩, ⟨false, 284455912⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 103894045043⟩, ⟨false, 41400832287⟩, ⟨false, 17081586448⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9782868479348158⟩, ⟨false, 9084175618524790⟩, ⟨false, 8481236839724888⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_01B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ ⟨199334813, 200000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2313537683428259354⟩ ⟨99009, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_02B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_01B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_02B0.lowPanels) (congrArg₂ List.append supOwnB0_01B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_02B0.lowPanels) (congrArg₂ List.append supOwnB0_01B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_02B0.lowPanels) (congrArg₂ List.append supOwnB0_01B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_02B0.lowPanels) (congrArg₂ List.append supOwnB0_01B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_02B0.lowPanels) (congrArg₂ List.append supOwnB0_01B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_02B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_02B0.highPanels) (congrArg₂ List.append supOwnB0_01B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_02B0.highPanels) (congrArg₂ List.append supOwnB0_01B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_02B0.highPanels) (congrArg₂ List.append supOwnB0_01B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_02B0.highPanels) (congrArg₂ List.append supOwnB0_01B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_02B0.highPanels)) = [])))))))))
    supOwnB0_01B0_fin

private theorem supOwnB0_01G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨201, 200⟩ ⟨101, 100⟩ ⟨23, 10⟩ ⟨199334813, 200000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2313537683428259354⟩ Data.Finite15To19.supOwnB0_02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_01G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_02B0] at hsc
  cases hsc with
  | head => exact supOwnB0_01B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_01Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_01Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_01_head supOwnB0_01_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_02G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_01G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_02_dbase :
    computeStripDBaseHi supOwnB0_02Strip.rhoLo supOwnB0_02Strip.rhoHi supOwnB0_02Strip.R
      supOwnB0_02Strip.bRhoHiHi supOwnB0_02Strip.bRhoLoHi supOwnB0_02Strip.sRhoLo = some ⟨false, 2315464014654115594⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_02Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_02G0_head :
    checkSupportHGroupHeader ⟨81, 80⟩ Data.Finite15To19.supOwnB0_03G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_02B0_bds :
    computeSubcellBounds ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ ⟨995844891, 1000000000⟩ ⟨false, 2315464014654115594⟩ ⟨19753, 20000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_03B0 =
      some (⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩, ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩, ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩, ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_03B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 21905227414222⟩, ⟨false, 26996984705428163⟩), (⟨false, 23687479835086⟩, ⟨false, 26968683045465520⟩), (⟨false, 25463193863568⟩, ⟨false, 26940432353575006⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_03B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2089381320355518⟩, ⟨false, 75966986292908316⟩), (⟨false, 2166060854137314⟩, ⟨false, 74028844625846476⟩), (⟨false, 2233227582665709⟩, ⟨false, 72168295641400600⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_03B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2448740295595346⟩, ⟨false, 14627731582875336⟩), (⟨false, 2351796115525953⟩, ⟨false, 13100295294259179⟩), (⟨false, 2246896645906493⟩, ⟨false, 11739225174242244⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_03B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1678461366689040⟩, ⟨false, 4060120783469338⟩), (⟨false, 1452426251218068⟩, ⟨false, 3295117144622505⟩), (⟨false, 1251122465474653⟩, ⟨false, 2677062997627790⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_03B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 605759791206247⟩, ⟨false, 761878132846449⟩), (⟨false, 455129679161014⟩, ⟨false, 542832419129945⟩), (⟨false, 340738218557438⟩, ⟨false, 387378008979365⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_03B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 37465369567928⟩, ⟨false, 20656273479668⟩, ⟨false, 11441160423518⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_03B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 4061842336⟩, ⟨false, 1140577516⟩, ⟨false, 322175522⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_03B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 115724441342⟩, ⟨false, 46958622370⟩, ⟨false, 19783766813⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_03B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9897867411896671⟩, ⟨false, 9194471326551891⟩, ⟨false, 8587436795236378⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ ⟨995844891, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨19753, 20000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_03B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 21905227414222⟩, ⟨false, 26996984705428163⟩), (⟨false, 23687479835086⟩, ⟨false, 26968683045465520⟩), (⟨false, 25463193863568⟩, ⟨false, 26940432353575006⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2089381320355518⟩, ⟨false, 75966986292908316⟩), (⟨false, 2166060854137314⟩, ⟨false, 74028844625846476⟩), (⟨false, 2233227582665709⟩, ⟨false, 72168295641400600⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2448740295595346⟩, ⟨false, 14627731582875336⟩), (⟨false, 2351796115525953⟩, ⟨false, 13100295294259179⟩), (⟨false, 2246896645906493⟩, ⟨false, 11739225174242244⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1678461366689040⟩, ⟨false, 4060120783469338⟩), (⟨false, 1452426251218068⟩, ⟨false, 3295117144622505⟩), (⟨false, 1251122465474653⟩, ⟨false, 2677062997627790⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 605759791206247⟩, ⟨false, 761878132846449⟩), (⟨false, 455129679161014⟩, ⟨false, 542832419129945⟩), (⟨false, 340738218557438⟩, ⟨false, 387378008979365⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 37465369567928⟩, ⟨false, 20656273479668⟩, ⟨false, 11441160423518⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 4061842336⟩, ⟨false, 1140577516⟩, ⟨false, 322175522⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 115724441342⟩, ⟨false, 46958622370⟩, ⟨false, 19783766813⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9897867411896671⟩, ⟨false, 9194471326551891⟩, ⟨false, 8587436795236378⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_02B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ ⟨995844891, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2315464014654115594⟩ ⟨19753, 20000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_03B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_02B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_03B0.lowPanels) (congrArg₂ List.append supOwnB0_02B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_03B0.lowPanels) (congrArg₂ List.append supOwnB0_02B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_03B0.lowPanels) (congrArg₂ List.append supOwnB0_02B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_03B0.lowPanels) (congrArg₂ List.append supOwnB0_02B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_03B0.lowPanels) (congrArg₂ List.append supOwnB0_02B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_03B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_03B0.highPanels) (congrArg₂ List.append supOwnB0_02B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_03B0.highPanels) (congrArg₂ List.append supOwnB0_02B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_03B0.highPanels) (congrArg₂ List.append supOwnB0_02B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_03B0.highPanels) (congrArg₂ List.append supOwnB0_02B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_03B0.highPanels)) = [])))))))))
    supOwnB0_02B0_fin

private theorem supOwnB0_02G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨101, 100⟩ ⟨81, 80⟩ ⟨23, 10⟩ ⟨995844891, 1000000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2315464014654115594⟩ Data.Finite15To19.supOwnB0_03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_02G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_03B0] at hsc
  cases hsc with
  | head => exact supOwnB0_02B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_02Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_02Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_02_head supOwnB0_02_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_03G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_02G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_03_dbase :
    computeStripDBaseHi supOwnB0_03Strip.rhoLo supOwnB0_03Strip.rhoHi supOwnB0_03Strip.R
      supOwnB0_03Strip.bRhoHiHi supOwnB0_03Strip.bRhoLoHi supOwnB0_03Strip.sRhoLo = some ⟨false, 2318355503741259914⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_03Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_03G0_head :
    checkSupportHGroupHeader ⟨813, 800⟩ Data.Finite15To19.supOwnB0_05G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_03B0_bds :
    computeSubcellBounds ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ ⟨497301429, 500000000⟩ ⟨false, 2318355503741259914⟩ ⟨123, 125⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_05B0 =
      some (⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩, ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩, ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩, ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_05B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 24440194121083⟩, ⟨false, 27001301777370110⟩), (⟨false, 26429328346525⟩, ⟨false, 26973351502854169⟩), (⟨false, 28411261490576⟩, ⟨false, 26945450927614300⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_05B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2245061642140950⟩, ⟨false, 76269373485456498⟩), (⟨false, 2329340965765454⟩, ⟨false, 74343344809942431⟩), (⟨false, 2403491796868499⟩, ⟨false, 72493567864918291⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_05B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2576871373685996⟩, ⟨false, 14876400643845615⟩), (⟨false, 2478867160751380⟩, ⟨false, 13340435913501299⟩), (⟨false, 2372095645392838⟩, ⟨false, 11969900665829846⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_05B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1765311611480764⟩, ⟨false, 4191751591958054⟩), (⟨false, 1531954566331580⟩, ⟨false, 3410409068974087⟩), (⟨false, 1323354437643004⟩, ⟨false, 2777559000470082⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_05B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 647474330984695⟩, ⟨false, 802380935656097⟩), (⟨false, 488831760616917⟩, ⟨false, 574011296958126⟩), (⟨false, 367720073915072⟩, ⟨false, 411277773982321⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_05B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 42760660166722⟩, ⟨false, 23794586720955⟩, ⟨false, 13301514086408⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_05B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 6472795392⟩, ⟨false, 1878594180⟩, ⟨false, 548432899⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_05B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 101603649897⟩, ⟨false, 41229258720⟩, ⟨false, 17405472976⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_05B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9332254192261107⟩, ⟨false, 8645068052264661⟩, ⟨false, 8052816522765715⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ ⟨497301429, 500000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨123, 125⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_05B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 24440194121083⟩, ⟨false, 27001301777370110⟩), (⟨false, 26429328346525⟩, ⟨false, 26973351502854169⟩), (⟨false, 28411261490576⟩, ⟨false, 26945450927614300⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2245061642140950⟩, ⟨false, 76269373485456498⟩), (⟨false, 2329340965765454⟩, ⟨false, 74343344809942431⟩), (⟨false, 2403491796868499⟩, ⟨false, 72493567864918291⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2576871373685996⟩, ⟨false, 14876400643845615⟩), (⟨false, 2478867160751380⟩, ⟨false, 13340435913501299⟩), (⟨false, 2372095645392838⟩, ⟨false, 11969900665829846⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1765311611480764⟩, ⟨false, 4191751591958054⟩), (⟨false, 1531954566331580⟩, ⟨false, 3410409068974087⟩), (⟨false, 1323354437643004⟩, ⟨false, 2777559000470082⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 647474330984695⟩, ⟨false, 802380935656097⟩), (⟨false, 488831760616917⟩, ⟨false, 574011296958126⟩), (⟨false, 367720073915072⟩, ⟨false, 411277773982321⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 42760660166722⟩, ⟨false, 23794586720955⟩, ⟨false, 13301514086408⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 6472795392⟩, ⟨false, 1878594180⟩, ⟨false, 548432899⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 101603649897⟩, ⟨false, 41229258720⟩, ⟨false, 17405472976⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9332254192261107⟩, ⟨false, 8645068052264661⟩, ⟨false, 8052816522765715⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_03B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ ⟨497301429, 500000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2318355503741259914⟩ ⟨123, 125⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_05B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_03B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_05B0.lowPanels) (congrArg₂ List.append supOwnB0_03B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_05B0.lowPanels) (congrArg₂ List.append supOwnB0_03B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_05B0.lowPanels) (congrArg₂ List.append supOwnB0_03B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_05B0.lowPanels) (congrArg₂ List.append supOwnB0_03B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_05B0.lowPanels) (congrArg₂ List.append supOwnB0_03B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_05B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_05B0.highPanels) (congrArg₂ List.append supOwnB0_03B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_05B0.highPanels) (congrArg₂ List.append supOwnB0_03B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_05B0.highPanels) (congrArg₂ List.append supOwnB0_03B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_05B0.highPanels) (congrArg₂ List.append supOwnB0_03B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_05B0.highPanels)) = [])))))))))
    supOwnB0_03B0_fin

private theorem supOwnB0_03G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨81, 80⟩ ⟨813, 800⟩ ⟨23, 10⟩ ⟨497301429, 500000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2318355503741259914⟩ Data.Finite15To19.supOwnB0_05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_03G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_05B0] at hsc
  cases hsc with
  | head => exact supOwnB0_03B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_03Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_03Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_03_head supOwnB0_03_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_05G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_03G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_04_dbase :
    computeStripDBaseHi supOwnB0_04Strip.rhoLo supOwnB0_04Strip.rhoHi supOwnB0_04Strip.R
      supOwnB0_04Strip.bRhoHiHi supOwnB0_04Strip.bRhoLoHi supOwnB0_04Strip.sRhoLo = some ⟨false, 2321249380528840275⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_04Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_04G0_head :
    checkSupportHGroupHeader ⟨51, 50⟩ Data.Finite15To19.supOwnB0_08G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_04B0_bds :
    computeSubcellBounds ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ ⟨62085181, 62500000⟩ ⟨false, 2321249380528840275⟩ ⟨98039, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_08B0 =
      some (⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩, ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩, ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩, ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_08B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 27074450759545⟩, ⟨false, 27001301777370110⟩), (⟨false, 29277997038267⟩, ⟨false, 26973351502854169⟩), (⟨false, 31473568455709⟩, ⟨false, 26945450927614300⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_08B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2417238232308407⟩, ⟨false, 76269363205728195⟩), (⟨false, 2508500648653795⟩, ⟨false, 74343335111667294⟩), (⟨false, 2588888882138640⟩, ⟨false, 72493558715207534⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_08B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2710901334869504⟩, ⟨false, 14876400643845615⟩), (⟨false, 2608130063571165⟩, ⟨false, 13340435913501299⟩), (⟨false, 2496105620634331⟩, ⟨false, 11969900665829846⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_08B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1832746321228100⟩, ⟨false, 4191751591958054⟩), (⟨false, 1590614142892265⟩, ⟨false, 3410409068974087⟩), (⟨false, 1374140544045989⟩, ⟨false, 2777559000470082⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_08B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 668845971268085⟩, ⟨false, 802380935656097⟩), (⟨false, 505114459515908⟩, ⟨false, 574011296958126⟩), (⟨false, 380075657669720⟩, ⟨false, 411277773982321⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_08B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 43565037404559⟩, ⟨false, 24268485527505⟩, ⟨false, 13581189813409⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_08B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 7537583934⟩, ⟨false, 2207646459⟩, ⟨false, 650458926⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_08B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 117365815993⟩, ⟨false, 47911686016⟩, ⟨false, 20326941688⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_08B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9501196769676359⟩, ⟨false, 8806812246896097⟩, ⟨false, 8208328613763619⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ ⟨62085181, 62500000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨98039, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_08B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 27074450759545⟩, ⟨false, 27001301777370110⟩), (⟨false, 29277997038267⟩, ⟨false, 26973351502854169⟩), (⟨false, 31473568455709⟩, ⟨false, 26945450927614300⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2417238232308407⟩, ⟨false, 76269363205728195⟩), (⟨false, 2508500648653795⟩, ⟨false, 74343335111667294⟩), (⟨false, 2588888882138640⟩, ⟨false, 72493558715207534⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2710901334869504⟩, ⟨false, 14876400643845615⟩), (⟨false, 2608130063571165⟩, ⟨false, 13340435913501299⟩), (⟨false, 2496105620634331⟩, ⟨false, 11969900665829846⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1832746321228100⟩, ⟨false, 4191751591958054⟩), (⟨false, 1590614142892265⟩, ⟨false, 3410409068974087⟩), (⟨false, 1374140544045989⟩, ⟨false, 2777559000470082⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 668845971268085⟩, ⟨false, 802380935656097⟩), (⟨false, 505114459515908⟩, ⟨false, 574011296958126⟩), (⟨false, 380075657669720⟩, ⟨false, 411277773982321⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 43565037404559⟩, ⟨false, 24268485527505⟩, ⟨false, 13581189813409⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 7537583934⟩, ⟨false, 2207646459⟩, ⟨false, 650458926⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 117365815993⟩, ⟨false, 47911686016⟩, ⟨false, 20326941688⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9501196769676359⟩, ⟨false, 8806812246896097⟩, ⟨false, 8208328613763619⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_04B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ ⟨62085181, 62500000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2321249380528840275⟩ ⟨98039, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_08B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_04B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_08B0.lowPanels) (congrArg₂ List.append supOwnB0_04B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_08B0.lowPanels) (congrArg₂ List.append supOwnB0_04B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_08B0.lowPanels) (congrArg₂ List.append supOwnB0_04B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_08B0.lowPanels) (congrArg₂ List.append supOwnB0_04B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_08B0.lowPanels) (congrArg₂ List.append supOwnB0_04B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_08B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_08B0.highPanels) (congrArg₂ List.append supOwnB0_04B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_08B0.highPanels) (congrArg₂ List.append supOwnB0_04B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_08B0.highPanels) (congrArg₂ List.append supOwnB0_04B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_08B0.highPanels) (congrArg₂ List.append supOwnB0_04B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_08B0.highPanels)) = [])))))))))
    supOwnB0_04B0_fin

private theorem supOwnB0_04G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨813, 800⟩ ⟨51, 50⟩ ⟨23, 10⟩ ⟨62085181, 62500000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2321249380528840275⟩ Data.Finite15To19.supOwnB0_08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_04G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_08B0] at hsc
  cases hsc with
  | head => exact supOwnB0_04B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_04Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_04Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_04_head supOwnB0_04_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_08G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_04G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_05_dbase :
    computeStripDBaseHi supOwnB0_05Strip.rhoLo supOwnB0_05Strip.rhoHi supOwnB0_05Strip.R
      supOwnB0_05Strip.bRhoHiHi supOwnB0_05Strip.bRhoLoHi supOwnB0_05Strip.sRhoLo = some ⟨false, 2323179959117519486⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_05Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_05G0_head :
    checkSupportHGroupHeader ⟨409, 400⟩ Data.Finite15To19.supOwnB0_10G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_05B0_bds :
    computeSubcellBounds ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ ⟨496268703, 500000000⟩ ⟨false, 2323179959117519486⟩ ⟨97799, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_10B0 =
      some (⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩, ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩, ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩, ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_10B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 28698776005446⟩, ⟨false, 27001301777370110⟩), (⟨false, 31034531755737⟩, ⟨false, 26973351502854169⟩), (⟨false, 33361835448089⟩, ⟨false, 26945450927614300⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_10B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2524034928889957⟩, ⟨false, 76269347450977583⟩), (⟨false, 2619631953208954⟩, ⟨false, 74343320375554621⟩), (⟨false, 2703888748206014⟩, ⟨false, 72493544931871823⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_10B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2796797917098642⟩, ⟨false, 14876400643845615⟩), (⟨false, 2690962446613211⟩, ⟨false, 13340435913501299⟩), (⟨false, 2575563151601029⟩, ⟨false, 11969900665829846⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_10B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1876431875213327⟩, ⟨false, 4191751591958054⟩), (⟨false, 1628609778635290⟩, ⟨false, 3410409068974087⟩), (⟨false, 1407031541866918⟩, ⟨false, 2777559000470082⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_10B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 682879739345832⟩, ⟨false, 802380935656097⟩), (⟨false, 515810984749164⟩, ⟨false, 574011296958126⟩), (⟨false, 388195572647274⟩, ⟨false, 411277773982321⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_10B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 44109833898141⟩, ⟨false, 24589711604586⟩, ⟨false, 13770919366779⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_10B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 8336543182⟩, ⟨false, 2456102225⟩, ⟨false, 728013880⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_10B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 127061164021⟩, ⟨false, 52233573696⟩, ⟨false, 22297647544⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_10B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9614930654096230⟩, ⟨false, 8915668381706581⟩, ⟨false, 8312980441119581⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ ⟨496268703, 500000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨97799, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_10B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 28698776005446⟩, ⟨false, 27001301777370110⟩), (⟨false, 31034531755737⟩, ⟨false, 26973351502854169⟩), (⟨false, 33361835448089⟩, ⟨false, 26945450927614300⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2524034928889957⟩, ⟨false, 76269347450977583⟩), (⟨false, 2619631953208954⟩, ⟨false, 74343320375554621⟩), (⟨false, 2703888748206014⟩, ⟨false, 72493544931871823⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2796797917098642⟩, ⟨false, 14876400643845615⟩), (⟨false, 2690962446613211⟩, ⟨false, 13340435913501299⟩), (⟨false, 2575563151601029⟩, ⟨false, 11969900665829846⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1876431875213327⟩, ⟨false, 4191751591958054⟩), (⟨false, 1628609778635290⟩, ⟨false, 3410409068974087⟩), (⟨false, 1407031541866918⟩, ⟨false, 2777559000470082⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 682879739345832⟩, ⟨false, 802380935656097⟩), (⟨false, 515810984749164⟩, ⟨false, 574011296958126⟩), (⟨false, 388195572647274⟩, ⟨false, 411277773982321⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 44109833898141⟩, ⟨false, 24589711604586⟩, ⟨false, 13770919366779⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 8336543182⟩, ⟨false, 2456102225⟩, ⟨false, 728013880⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 127061164021⟩, ⟨false, 52233573696⟩, ⟨false, 22297647544⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9614930654096230⟩, ⟨false, 8915668381706581⟩, ⟨false, 8312980441119581⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_05B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ ⟨496268703, 500000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2323179959117519486⟩ ⟨97799, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_10B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_05B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_10B0.lowPanels) (congrArg₂ List.append supOwnB0_05B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_10B0.lowPanels) (congrArg₂ List.append supOwnB0_05B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_10B0.lowPanels) (congrArg₂ List.append supOwnB0_05B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_10B0.lowPanels) (congrArg₂ List.append supOwnB0_05B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_10B0.lowPanels) (congrArg₂ List.append supOwnB0_05B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_10B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_10B0.highPanels) (congrArg₂ List.append supOwnB0_05B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_10B0.highPanels) (congrArg₂ List.append supOwnB0_05B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_10B0.highPanels) (congrArg₂ List.append supOwnB0_05B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_10B0.highPanels) (congrArg₂ List.append supOwnB0_05B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_10B0.highPanels)) = [])))))))))
    supOwnB0_05B0_fin

private theorem supOwnB0_05G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨51, 50⟩ ⟨409, 400⟩ ⟨23, 10⟩ ⟨496268703, 500000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2323179959117519486⟩ Data.Finite15To19.supOwnB0_10G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_05G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_10B0] at hsc
  cases hsc with
  | head => exact supOwnB0_05B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_05Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_05Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_05_head supOwnB0_05_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_10G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_05G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_06_dbase :
    computeStripDBaseHi supOwnB0_06Strip.rhoLo supOwnB0_06Strip.rhoHi supOwnB0_06Strip.R
      supOwnB0_06Strip.bRhoHiHi supOwnB0_06Strip.bRhoLoHi supOwnB0_06Strip.sRhoLo = some ⟨false, 2325111596088139926⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_06Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_06G0_head :
    checkSupportHGroupHeader ⟨41, 40⟩ Data.Finite15To19.supOwnB0_12G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_06B0_bds :
    computeSubcellBounds ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ ⟨495856417, 500000000⟩ ⟨false, 2325111596088139926⟩ ⟨2439, 2500⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_12B0 =
      some (⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩, ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩, ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩, ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_12B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 30238537094312⟩, ⟨false, 27001301777370110⟩), (⟨false, 32699618762295⟩, ⟨false, 26973351502854169⟩), (⟨false, 35151795930466⟩, ⟨false, 26945450927614300⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_12B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2627953928078109⟩, ⟨false, 76269357820452491⟩), (⟨false, 2727766346449152⟩, ⟨false, 74343329990084017⟩), (⟨false, 2815791480834710⟩, ⟨false, 72493553844404866⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_12B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2878868246671874⟩, ⟨false, 14876400643845615⟩), (⟨false, 2770057135584481⟩, ⟨false, 13340435913501299⟩), (⟨false, 2651388853560354⟩, ⟨false, 11969900665829846⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_12B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1919182970590895⟩, ⟨false, 4191751591958054⟩), (⟨false, 1665788854187074⟩, ⟨false, 3410409068974087⟩), (⟨false, 1439212196321723⟩, ⟨false, 2777559000470082⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_12B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 696755668514131⟩, ⟨false, 802380935656097⟩), (⟨false, 526390739308664⟩, ⟨false, 574011296958126⟩), (⟨false, 396229409749997⟩, ⟨false, 411277773982321⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_12B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 44661572729762⟩, ⟨false, 24915241227353⟩, ⟨false, 13963316495381⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_12B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 9215328343⟩, ⟨false, 2730672941⟩, ⟨false, 814160709⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_12B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 140881864747⟩, ⟨false, 57614388271⟩, ⟨false, 24445295604⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_12B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9732280351831294⟩, ⟨false, 9028285291544804⟩, ⟨false, 8421564263849420⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ ⟨495856417, 500000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨2439, 2500⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_12B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 30238537094312⟩, ⟨false, 27001301777370110⟩), (⟨false, 32699618762295⟩, ⟨false, 26973351502854169⟩), (⟨false, 35151795930466⟩, ⟨false, 26945450927614300⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2627953928078109⟩, ⟨false, 76269357820452491⟩), (⟨false, 2727766346449152⟩, ⟨false, 74343329990084017⟩), (⟨false, 2815791480834710⟩, ⟨false, 72493553844404866⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2878868246671874⟩, ⟨false, 14876400643845615⟩), (⟨false, 2770057135584481⟩, ⟨false, 13340435913501299⟩), (⟨false, 2651388853560354⟩, ⟨false, 11969900665829846⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1919182970590895⟩, ⟨false, 4191751591958054⟩), (⟨false, 1665788854187074⟩, ⟨false, 3410409068974087⟩), (⟨false, 1439212196321723⟩, ⟨false, 2777559000470082⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 696755668514131⟩, ⟨false, 802380935656097⟩), (⟨false, 526390739308664⟩, ⟨false, 574011296958126⟩), (⟨false, 396229409749997⟩, ⟨false, 411277773982321⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 44661572729762⟩, ⟨false, 24915241227353⟩, ⟨false, 13963316495381⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 9215328343⟩, ⟨false, 2730672941⟩, ⟨false, 814160709⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 140881864747⟩, ⟨false, 57614388271⟩, ⟨false, 24445295604⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9732280351831294⟩, ⟨false, 9028285291544804⟩, ⟨false, 8421564263849420⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_06B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ ⟨495856417, 500000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2325111596088139926⟩ ⟨2439, 2500⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_12B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_06B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_12B0.lowPanels) (congrArg₂ List.append supOwnB0_06B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_12B0.lowPanels) (congrArg₂ List.append supOwnB0_06B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_12B0.lowPanels) (congrArg₂ List.append supOwnB0_06B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_12B0.lowPanels) (congrArg₂ List.append supOwnB0_06B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_12B0.lowPanels) (congrArg₂ List.append supOwnB0_06B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_12B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_12B0.highPanels) (congrArg₂ List.append supOwnB0_06B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_12B0.highPanels) (congrArg₂ List.append supOwnB0_06B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_12B0.highPanels) (congrArg₂ List.append supOwnB0_06B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_12B0.highPanels) (congrArg₂ List.append supOwnB0_06B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_12B0.highPanels)) = [])))))))))
    supOwnB0_06B0_fin

private theorem supOwnB0_06G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨409, 400⟩ ⟨41, 40⟩ ⟨23, 10⟩ ⟨495856417, 500000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2325111596088139926⟩ Data.Finite15To19.supOwnB0_12G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_06G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_12B0] at hsc
  cases hsc with
  | head => exact supOwnB0_06B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_06Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_06Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_06_head supOwnB0_06_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_12G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_06G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen.Data.Finite12To14
