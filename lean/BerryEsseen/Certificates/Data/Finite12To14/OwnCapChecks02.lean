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

private theorem supOwnB0_14_dbase :
    computeStripDBaseHi supOwnB0_14Strip.rhoLo supOwnB0_14Strip.rhoHi supOwnB0_14Strip.R
      supOwnB0_14Strip.bRhoHiHi supOwnB0_14Strip.bRhoLoHi supOwnB0_14Strip.sRhoLo = some ⟨false, 2342543855706908298⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_14Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_14G0_head :
    checkSupportHGroupHeader ⟨419, 400⟩ Data.Finite15To19.supOwnB0_28G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_14B0_bds :
    computeSubcellBounds ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ ⟨984332909, 1000000000⟩ ⟨false, 2342543855706908298⟩ ⟨19093, 20000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_28B0 =
      some (⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩, ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩, ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩, ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_28B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 41674423189450⟩, ⟨false, 27001301777370110⟩), (⟨false, 45066299628051⟩, ⟨false, 26973351502854169⟩), (⟨false, 48445910134408⟩, ⟨false, 26945450927614300⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_28B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3427946789800527⟩, ⟨false, 76269373485456498⟩), (⟨false, 3559918564146576⟩, ⟨false, 74343344809942431⟩), (⟨false, 3676647544430267⟩, ⟨false, 72493567864918291⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_28B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3522754193336012⟩, ⟨false, 14876400643845615⟩), (⟨false, 3390970671606547⟩, ⟨false, 13340435913501299⟩), (⟨false, 3247000420043802⟩, ⟨false, 11969900665829846⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_28B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2270314789493274⟩, ⟨false, 4191751591958054⟩), (⟨false, 1971024847309406⟩, ⟨false, 3410409068974087⟩), (⟨false, 1703290931910637⟩, ⟨false, 2777559000470082⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_28B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 815988447164876⟩, ⟨false, 802380935656097⟩), (⟨false, 617453454781691⟩, ⟨false, 574011296958126⟩), (⟨false, 465490236334557⟩, ⟨false, 411277773982321⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_28B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 49955781072521⟩, ⟨false, 28049090058926⟩, ⟨false, 15821643550261⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_28B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 22521903805⟩, ⟨false, 6978931553⟩, ⟨false, 2178991279⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_28B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 285970471365⟩, ⟨false, 119099338001⟩, ⟨false, 51052850278⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_28B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10811370663863663⟩, ⟨false, 10057034214502269⟩, ⟨false, 9408073157217505⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ ⟨984332909, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨19093, 20000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_28B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 41674423189450⟩, ⟨false, 27001301777370110⟩), (⟨false, 45066299628051⟩, ⟨false, 26973351502854169⟩), (⟨false, 48445910134408⟩, ⟨false, 26945450927614300⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3427946789800527⟩, ⟨false, 76269373485456498⟩), (⟨false, 3559918564146576⟩, ⟨false, 74343344809942431⟩), (⟨false, 3676647544430267⟩, ⟨false, 72493567864918291⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3522754193336012⟩, ⟨false, 14876400643845615⟩), (⟨false, 3390970671606547⟩, ⟨false, 13340435913501299⟩), (⟨false, 3247000420043802⟩, ⟨false, 11969900665829846⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2270314789493274⟩, ⟨false, 4191751591958054⟩), (⟨false, 1971024847309406⟩, ⟨false, 3410409068974087⟩), (⟨false, 1703290931910637⟩, ⟨false, 2777559000470082⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 815988447164876⟩, ⟨false, 802380935656097⟩), (⟨false, 617453454781691⟩, ⟨false, 574011296958126⟩), (⟨false, 465490236334557⟩, ⟨false, 411277773982321⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 49955781072521⟩, ⟨false, 28049090058926⟩, ⟨false, 15821643550261⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 22521903805⟩, ⟨false, 6978931553⟩, ⟨false, 2178991279⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 285970471365⟩, ⟨false, 119099338001⟩, ⟨false, 51052850278⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10811370663863663⟩, ⟨false, 10057034214502269⟩, ⟨false, 9408073157217505⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_14B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ ⟨984332909, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2342543855706908298⟩ ⟨19093, 20000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_28B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_14B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_28B0.lowPanels) (congrArg₂ List.append supOwnB0_14B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_28B0.lowPanels) (congrArg₂ List.append supOwnB0_14B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_28B0.lowPanels) (congrArg₂ List.append supOwnB0_14B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_28B0.lowPanels) (congrArg₂ List.append supOwnB0_14B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_28B0.lowPanels) (congrArg₂ List.append supOwnB0_14B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_28B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_28B0.highPanels) (congrArg₂ List.append supOwnB0_14B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_28B0.highPanels) (congrArg₂ List.append supOwnB0_14B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_28B0.highPanels) (congrArg₂ List.append supOwnB0_14B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_28B0.highPanels) (congrArg₂ List.append supOwnB0_14B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1365913458640956540⟩, ⟨false, 1365913458640956540⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_28B0.highPanels)) = [])))))))))
    supOwnB0_14B0_fin

private theorem supOwnB0_14G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨209, 200⟩ ⟨419, 400⟩ ⟨23, 10⟩ ⟨984332909, 1000000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2342543855706908298⟩ Data.Finite15To19.supOwnB0_28G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_14G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_28B0] at hsc
  cases hsc with
  | head => exact supOwnB0_14B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_14Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_14Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_14_head supOwnB0_14_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_28G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_14G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_15_dbase :
    computeStripDBaseHi supOwnB0_15Strip.rhoLo supOwnB0_15Strip.rhoHi supOwnB0_15Strip.R
      supOwnB0_15Strip.bRhoHiHi supOwnB0_15Strip.bRhoLoHi supOwnB0_15Strip.sRhoLo = some ⟨false, 2344486038450531377⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_15Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_15G0_head :
    checkSupportHGroupHeader ⟨21, 20⟩ Data.Finite15To19.supOwnB0_29G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_15B0_bds :
    computeSubcellBounds ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ ⟨245879371, 250000000⟩ ⟨false, 2344486038450531377⟩ ⟨47619, 50000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_29B0 =
      some (⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩, ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩, ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩, ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_29B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 42764038110037⟩, ⟨false, 27001301777370110⟩), (⟨false, 46244600532601⟩, ⟨false, 26973351502854169⟩), (⟨false, 49712576677083⟩, ⟨false, 26945450927614300⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_29B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3506081040396126⟩, ⟨false, 76269373485456498⟩), (⟨false, 3641171113423705⟩, ⟨false, 74343344809942431⟩), (⟨false, 3760678411266636⟩, ⟨false, 72493567864918291⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_29B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3586666805260647⟩, ⟨false, 14876400643845615⟩), (⟨false, 3452680700031612⟩, ⟨false, 13340435913501299⟩), (⟨false, 3306265776193388⟩, ⟨false, 11969900665829846⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_29B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2306294254316496⟩, ⟨false, 4191751591958054⟩), (⟨false, 2002289230781272⟩, ⟨false, 3410409068974087⟩), (⟨false, 1730328229911063⟩, ⟨false, 2777559000470082⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_29B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 828735970351725⟩, ⟨false, 802380935656097⟩), (⟨false, 627206228548251⟩, ⟨false, 574011296958126⟩), (⟨false, 472920416385746⟩, ⟨false, 411277773982321⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_29B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 50582403884945⟩, ⟨false, 28421181055794⟩, ⟨false, 16042988495058⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_29B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 24889799119⟩, ⟨false, 7746301678⟩, ⟨false, 2429327900⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_29B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 310066789797⟩, ⟨false, 129328776709⟩, ⟨false, 55478761928⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_29B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10938225886023540⟩, ⟨false, 10177367640952377⟩, ⟨false, 9523079463615852⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ ⟨245879371, 250000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨47619, 50000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_29B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 42764038110037⟩, ⟨false, 27001301777370110⟩), (⟨false, 46244600532601⟩, ⟨false, 26973351502854169⟩), (⟨false, 49712576677083⟩, ⟨false, 26945450927614300⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3506081040396126⟩, ⟨false, 76269373485456498⟩), (⟨false, 3641171113423705⟩, ⟨false, 74343344809942431⟩), (⟨false, 3760678411266636⟩, ⟨false, 72493567864918291⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3586666805260647⟩, ⟨false, 14876400643845615⟩), (⟨false, 3452680700031612⟩, ⟨false, 13340435913501299⟩), (⟨false, 3306265776193388⟩, ⟨false, 11969900665829846⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2306294254316496⟩, ⟨false, 4191751591958054⟩), (⟨false, 2002289230781272⟩, ⟨false, 3410409068974087⟩), (⟨false, 1730328229911063⟩, ⟨false, 2777559000470082⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 828735970351725⟩, ⟨false, 802380935656097⟩), (⟨false, 627206228548251⟩, ⟨false, 574011296958126⟩), (⟨false, 472920416385746⟩, ⟨false, 411277773982321⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 50582403884945⟩, ⟨false, 28421181055794⟩, ⟨false, 16042988495058⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 24889799119⟩, ⟨false, 7746301678⟩, ⟨false, 2429327900⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 310066789797⟩, ⟨false, 129328776709⟩, ⟨false, 55478761928⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10938225886023540⟩, ⟨false, 10177367640952377⟩, ⟨false, 9523079463615852⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_15B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ ⟨245879371, 250000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2344486038450531377⟩ ⟨47619, 50000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_29B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_15B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_29B0.lowPanels) (congrArg₂ List.append supOwnB0_15B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_29B0.lowPanels) (congrArg₂ List.append supOwnB0_15B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_29B0.lowPanels) (congrArg₂ List.append supOwnB0_15B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_29B0.lowPanels) (congrArg₂ List.append supOwnB0_15B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_29B0.lowPanels) (congrArg₂ List.append supOwnB0_15B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_29B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_29B0.highPanels) (congrArg₂ List.append supOwnB0_15B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_29B0.highPanels) (congrArg₂ List.append supOwnB0_15B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_29B0.highPanels) (congrArg₂ List.append supOwnB0_15B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_29B0.highPanels) (congrArg₂ List.append supOwnB0_15B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1377123561484857041⟩, ⟨false, 1377123561484857041⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_29B0.highPanels)) = [])))))))))
    supOwnB0_15B0_fin

private theorem supOwnB0_15G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨419, 400⟩ ⟨21, 20⟩ ⟨23, 10⟩ ⟨245879371, 250000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2344486038450531377⟩ Data.Finite15To19.supOwnB0_29G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_15G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_29B0] at hsc
  cases hsc with
  | head => exact supOwnB0_15B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_15Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_15Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_15_head supOwnB0_15_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_29G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_15G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_16_dbase :
    computeStripDBaseHi supOwnB0_16Strip.rhoLo supOwnB0_16Strip.rhoHi supOwnB0_16Strip.R
      supOwnB0_16Strip.bRhoHiHi supOwnB0_16Strip.bRhoLoHi supOwnB0_16Strip.sRhoLo = some ⟨false, 2348373550260563608⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_16Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_16G0_head :
    checkSupportHGroupHeader ⟨211, 200⟩ Data.Finite15To19.supOwnB0_31G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_16B0_bds :
    computeSubcellBounds ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ ⟨981889363, 1000000000⟩ ⟨false, 2348373550260563608⟩ ⟨47393, 50000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_31B0 =
      some (⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩, ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩, ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩, ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_31B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 44868843690716⟩, ⟨false, 27001301777370110⟩), (⟨false, 48520720090603⟩, ⟨false, 26973351502854169⟩), (⟨false, 52159391333629⟩, ⟨false, 26945450927614300⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_31B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3658690289077638⟩, ⟨false, 76269373485456498⟩), (⟨false, 3799850506914190⟩, ⟨false, 74343344809942431⟩), (⟨false, 3924762586716177⟩, ⟨false, 72493567864918291⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_31B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3716169423157656⟩, ⟨false, 14876400643845615⟩), (⟨false, 3577527044041793⟩, ⟨false, 13340435913501299⟩), (⟨false, 3425989178839916⟩, ⟨false, 11969900665829846⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_31B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2374035455085907⟩, ⟨false, 4191751591958054⟩), (⟨false, 2061083944699283⟩, ⟨false, 3410409068974087⟩), (⟨false, 1781115063271252⟩, ⟨false, 2777559000470082⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_31B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 853996112833411⟩, ⟨false, 802380935656097⟩), (⟨false, 646542141484057⟩, ⟨false, 574011296958126⟩), (⟨false, 487658894311745⟩, ⟨false, 411277773982321⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_31B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 51859969806291⟩, ⟨false, 29180532492902⟩, ⟨false, 16495138330926⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_31B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 30435366825⟩, ⟨false, 9553820977⟩, ⟨false, 3022139586⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_31B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 363327711609⟩, ⟨false, 152251731896⟩, ⟨false, 65510832340⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_31B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11197222317959365⟩, ⟨false, 10422616613145559⟩, ⟨false, 9757116644212648⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ ⟨981889363, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨47393, 50000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_31B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 44868843690716⟩, ⟨false, 27001301777370110⟩), (⟨false, 48520720090603⟩, ⟨false, 26973351502854169⟩), (⟨false, 52159391333629⟩, ⟨false, 26945450927614300⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3658690289077638⟩, ⟨false, 76269373485456498⟩), (⟨false, 3799850506914190⟩, ⟨false, 74343344809942431⟩), (⟨false, 3924762586716177⟩, ⟨false, 72493567864918291⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3716169423157656⟩, ⟨false, 14876400643845615⟩), (⟨false, 3577527044041793⟩, ⟨false, 13340435913501299⟩), (⟨false, 3425989178839916⟩, ⟨false, 11969900665829846⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2374035455085907⟩, ⟨false, 4191751591958054⟩), (⟨false, 2061083944699283⟩, ⟨false, 3410409068974087⟩), (⟨false, 1781115063271252⟩, ⟨false, 2777559000470082⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 853996112833411⟩, ⟨false, 802380935656097⟩), (⟨false, 646542141484057⟩, ⟨false, 574011296958126⟩), (⟨false, 487658894311745⟩, ⟨false, 411277773982321⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 51859969806291⟩, ⟨false, 29180532492902⟩, ⟨false, 16495138330926⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 30435366825⟩, ⟨false, 9553820977⟩, ⟨false, 3022139586⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 363327711609⟩, ⟨false, 152251731896⟩, ⟨false, 65510832340⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11197222317959365⟩, ⟨false, 10422616613145559⟩, ⟨false, 9757116644212648⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_16B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ ⟨981889363, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2348373550260563608⟩ ⟨47393, 50000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_31B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_16B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_31B0.lowPanels) (congrArg₂ List.append supOwnB0_16B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_31B0.lowPanels) (congrArg₂ List.append supOwnB0_16B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_31B0.lowPanels) (congrArg₂ List.append supOwnB0_16B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_31B0.lowPanels) (congrArg₂ List.append supOwnB0_16B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_31B0.lowPanels) (congrArg₂ List.append supOwnB0_16B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_31B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_31B0.highPanels) (congrArg₂ List.append supOwnB0_16B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_31B0.highPanels) (congrArg₂ List.append supOwnB0_16B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_31B0.highPanels) (congrArg₂ List.append supOwnB0_16B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_31B0.highPanels) (congrArg₂ List.append supOwnB0_16B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1399543767172658048⟩, ⟨false, 1399543767172658048⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_31B0.highPanels)) = [])))))))))
    supOwnB0_16B0_fin

private theorem supOwnB0_16G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨21, 20⟩ ⟨211, 200⟩ ⟨23, 10⟩ ⟨981889363, 1000000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2348373550260563608⟩ Data.Finite15To19.supOwnB0_31G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_16G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_31B0] at hsc
  cases hsc with
  | head => exact supOwnB0_16B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_16Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_16Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_16_head supOwnB0_16_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_31G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_16G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_17_dbase :
    computeStripDBaseHi supOwnB0_17Strip.rhoLo supOwnB0_17Strip.rhoHi supOwnB0_17Strip.R
      supOwnB0_17Strip.bRhoHiHi supOwnB0_17Strip.bRhoLoHi supOwnB0_17Strip.sRhoLo = some ⟨false, 2352265252940265084⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_17Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_17G0_head :
    checkSupportHGroupHeader ⟨53, 50⟩ Data.Finite15To19.supOwnB0_33G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_17B0_bds :
    computeSubcellBounds ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ ⟨980264877, 1000000000⟩ ⟨false, 2352265252940265084⟩ ⟨94339, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_33B0 =
      some (⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩, ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩, ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩, ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_33B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 45998262152510⟩, ⟨false, 27005592439189021⟩), (⟨false, 49743202036494⟩, ⟨false, 26977991505953267⟩), (⟨false, 53474774335552⟩, ⟨false, 26950439026709906⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_33B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3752066662558632⟩, ⟨false, 76571717539669193⟩), (⟨false, 3898902694579799⟩, ⟨false, 74657943261525620⟩), (⟨false, 4029169933434816⟩, ⟨false, 72819086894175530⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_33B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3825642699664029⟩, ⟨false, 15127874235777658⟩), (⟨false, 3688431009726301⟩, ⟨false, 13583616914738080⟩), (⟨false, 3537420277298304⟩, ⟨false, 12203812579287151⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_33B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2462632660748828⟩, ⟨false, 4326874822431343⟩), (⟨false, 2143784453075041⟩, ⟨false, 3529059770830100⟩), (⟨false, 1857549617784819⟩, ⟨false, 2881242127517591⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_33B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 907851940390516⟩, ⟨false, 844789209821699⟩), (⟨false, 690621392061497⟩, ⟨false, 606790551658917⟩), (⟨false, 523377687800927⟩, ⟨false, 436506176677412⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_33B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 59062563901624⟩, ⟨false, 33535594794101⟩, ⟨false, 19128929659654⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_33B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 44558609881⟩, ⟨false, 14380998926⟩, ⟨false, 4676129792⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_33B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 337809337198⟩, ⟨false, 139454056964⟩, ⟨false, 59086474881⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_33B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10652852508076430⟩, ⟨false, 9891917234517688⟩, ⟨false, 9238745812073251⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ ⟨980264877, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨94339, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_33B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 45998262152510⟩, ⟨false, 27005592439189021⟩), (⟨false, 49743202036494⟩, ⟨false, 26977991505953267⟩), (⟨false, 53474774335552⟩, ⟨false, 26950439026709906⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3752066662558632⟩, ⟨false, 76571717539669193⟩), (⟨false, 3898902694579799⟩, ⟨false, 74657943261525620⟩), (⟨false, 4029169933434816⟩, ⟨false, 72819086894175530⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3825642699664029⟩, ⟨false, 15127874235777658⟩), (⟨false, 3688431009726301⟩, ⟨false, 13583616914738080⟩), (⟨false, 3537420277298304⟩, ⟨false, 12203812579287151⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2462632660748828⟩, ⟨false, 4326874822431343⟩), (⟨false, 2143784453075041⟩, ⟨false, 3529059770830100⟩), (⟨false, 1857549617784819⟩, ⟨false, 2881242127517591⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 907851940390516⟩, ⟨false, 844789209821699⟩), (⟨false, 690621392061497⟩, ⟨false, 606790551658917⟩), (⟨false, 523377687800927⟩, ⟨false, 436506176677412⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 59062563901624⟩, ⟨false, 33535594794101⟩, ⟨false, 19128929659654⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 44558609881⟩, ⟨false, 14380998926⟩, ⟨false, 4676129792⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 337809337198⟩, ⟨false, 139454056964⟩, ⟨false, 59086474881⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10652852508076430⟩, ⟨false, 9891917234517688⟩, ⟨false, 9238745812073251⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_17B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ ⟨980264877, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2352265252940265084⟩ ⟨94339, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_33B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_17B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_33B0.lowPanels) (congrArg₂ List.append supOwnB0_17B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_33B0.lowPanels) (congrArg₂ List.append supOwnB0_17B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_33B0.lowPanels) (congrArg₂ List.append supOwnB0_17B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_33B0.lowPanels) (congrArg₂ List.append supOwnB0_17B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_33B0.lowPanels) (congrArg₂ List.append supOwnB0_17B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_33B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_33B0.highPanels) (congrArg₂ List.append supOwnB0_17B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_33B0.highPanels) (congrArg₂ List.append supOwnB0_17B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_33B0.highPanels) (congrArg₂ List.append supOwnB0_17B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_33B0.highPanels) (congrArg₂ List.append supOwnB0_17B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1421963972860459055⟩, ⟨false, 1421963972860459055⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_33B0.highPanels)) = [])))))))))
    supOwnB0_17B0_fin

private theorem supOwnB0_17G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨211, 200⟩ ⟨53, 50⟩ ⟨23, 10⟩ ⟨980264877, 1000000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2352265252940265084⟩ Data.Finite15To19.supOwnB0_33G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_17G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_33B0] at hsc
  cases hsc with
  | head => exact supOwnB0_17B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_17Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_17Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_17_head supOwnB0_17_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_33G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_17G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_18_dbase :
    computeStripDBaseHi supOwnB0_18Strip.rhoLo supOwnB0_18Strip.rhoHi supOwnB0_18Strip.R
      supOwnB0_18Strip.bRhoHiHi supOwnB0_18Strip.bRhoLoHi supOwnB0_18Strip.sRhoLo = some ⟨false, 2356161139572106779⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_18Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_18G0_head :
    checkSupportHGroupHeader ⟨213, 200⟩ Data.Finite15To19.supOwnB0_34G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_18B0_bds :
    computeSubcellBounds ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ ⟨48932201, 50000000⟩ ⟨false, 2356161139572106779⟩ ⟨11737, 12500⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_34B0 =
      some (⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩, ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩, ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩, ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_34B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 46988307031720⟩, ⟨false, 27009856668661400⟩), (⟨false, 50815007826735⟩, ⟨false, 26982603028771938⟩), (⟨false, 54628225814867⟩, ⟨false, 26955396620823614⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_34B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3837029065394234⟩, ⟨false, 76873996654745193⟩), (⟨false, 3989272624075373⟩, ⟨false, 74972616870081529⟩), (⟨false, 4124668760125458⟩, ⟨false, 73144828655071870⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_34B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 3523487951583882⟩, ⟨false, 14366290137322399⟩), (⟨false, 3418543482150028⟩, ⟨false, 12958573719940202⟩), (⟨false, 3298683414015037⟩, ⟨false, 11693703839581843⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_34B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2544099780753776⟩, ⟨false, 4955161861458746⟩), (⟨false, 2262618641594679⟩, ⟨false, 4117047480370840⟩), (⟨false, 2002174866002632⟩, ⟨false, 3423186426863320⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_34B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1181371581366856⟩, ⟨false, 1269409258418918⟩), (⟨false, 937673814839102⟩, ⟨false, 948279809661669⟩), (⟨false, 740839545827519⟩, ⟨false, 709165904213260⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_34B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 185541484455758⟩, ⟨false, 114294634097631⟩, ⟨false, 70717421399260⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_34B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 165147353317⟩, ⟨false, 59678391098⟩, ⟨false, 21712511354⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_34B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 336302805769⟩, ⟨false, 139649091056⟩, ⟨false, 59770621049⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_34B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10120425779619577⟩, ⟨false, 9373630806301802⟩, ⟨false, 8733429049876174⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ ⟨48932201, 50000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨11737, 12500⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_34B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 46988307031720⟩, ⟨false, 27009856668661400⟩), (⟨false, 50815007826735⟩, ⟨false, 26982603028771938⟩), (⟨false, 54628225814867⟩, ⟨false, 26955396620823614⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3837029065394234⟩, ⟨false, 76873996654745193⟩), (⟨false, 3989272624075373⟩, ⟨false, 74972616870081529⟩), (⟨false, 4124668760125458⟩, ⟨false, 73144828655071870⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 3523487951583882⟩, ⟨false, 14366290137322399⟩), (⟨false, 3418543482150028⟩, ⟨false, 12958573719940202⟩), (⟨false, 3298683414015037⟩, ⟨false, 11693703839581843⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2544099780753776⟩, ⟨false, 4955161861458746⟩), (⟨false, 2262618641594679⟩, ⟨false, 4117047480370840⟩), (⟨false, 2002174866002632⟩, ⟨false, 3423186426863320⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 1181371581366856⟩, ⟨false, 1269409258418918⟩), (⟨false, 937673814839102⟩, ⟨false, 948279809661669⟩), (⟨false, 740839545827519⟩, ⟨false, 709165904213260⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 185541484455758⟩, ⟨false, 114294634097631⟩, ⟨false, 70717421399260⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 165147353317⟩, ⟨false, 59678391098⟩, ⟨false, 21712511354⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 336302805769⟩, ⟨false, 139649091056⟩, ⟨false, 59770621049⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10120425779619577⟩, ⟨false, 9373630806301802⟩, ⟨false, 8733429049876174⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_18B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ ⟨48932201, 50000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2356161139572106779⟩ ⟨11737, 12500⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_34B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_18B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_34B0.lowPanels) (congrArg₂ List.append supOwnB0_18B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_34B0.lowPanels) (congrArg₂ List.append supOwnB0_18B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_34B0.lowPanels) (congrArg₂ List.append supOwnB0_18B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_34B0.lowPanels) (congrArg₂ List.append supOwnB0_18B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_34B0.lowPanels) (congrArg₂ List.append supOwnB0_18B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_34B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_34B0.highPanels) (congrArg₂ List.append supOwnB0_18B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_34B0.highPanels) (congrArg₂ List.append supOwnB0_18B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_34B0.highPanels) (congrArg₂ List.append supOwnB0_18B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_34B0.highPanels) (congrArg₂ List.append supOwnB0_18B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1444384178548260062⟩, ⟨false, 1444384178548260062⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_34B0.highPanels)) = [])))))))))
    supOwnB0_18B0_fin

private theorem supOwnB0_18G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨53, 50⟩ ⟨213, 200⟩ ⟨23, 10⟩ ⟨48932201, 50000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2356161139572106779⟩ Data.Finite15To19.supOwnB0_34G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_18G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_34B0] at hsc
  cases hsc with
  | head => exact supOwnB0_18B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_18Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_18Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_18_head supOwnB0_18_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_34G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_18G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_19_dbase :
    computeStripDBaseHi supOwnB0_19Strip.rhoLo supOwnB0_19Strip.rhoHi supOwnB0_19Strip.R
      supOwnB0_19Strip.bRhoHiHi supOwnB0_19Strip.bRhoLoHi supOwnB0_19Strip.sRhoLo = some ⟨false, 2360061202085638160⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_19Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_19G0_head :
    checkSupportHGroupHeader ⟨107, 100⟩ Data.Finite15To19.supOwnB0_35G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_19B0_bds :
    computeSubcellBounds ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ ⟨195405357, 200000000⟩ ⟨false, 2360061202085638160⟩ ⟨93457, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_35B0 =
      some (⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩, ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩, ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩, ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_35B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 49732043576744⟩, ⟨false, 27005592439189021⟩), (⟨false, 53780974794583⟩, ⟨false, 26977991505953267⟩), (⟨false, 57815454296438⟩, ⟨false, 26950439026709906⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_35B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4025804154125230⟩, ⟨false, 76571717539669193⟩), (⟨false, 4183656792125474⟩, ⟨false, 74657943261525620⟩), (⟨false, 4323752289127663⟩, ⟨false, 72819086894175530⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_35B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4062113517140105⟩, ⟨false, 15127874235777658⟩), (⟨false, 3916766691562839⟩, ⟨false, 13583616914738080⟩), (⟨false, 3756733368167997⟩, ⟨false, 12203812579287151⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_35B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2590213471244336⟩, ⟨false, 4326874822431343⟩), (⟨false, 2254995146437781⟩, ⟨false, 3529059770830100⟩), (⟨false, 1954031884444999⟩, ⟨false, 2881242127517591⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_35B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 958640191372590⟩, ⟨false, 844789209821699⟩), (⟨false, 729732550621623⟩, ⟨false, 606790551658917⟩), (⟨false, 553365852106001⟩, ⟨false, 436506176677412⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_35B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 61993918904422⟩, ⟨false, 35296872569060⟩, ⟨false, 20189024803791⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_35B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 65089123701⟩, ⟨false, 21361723552⟩, ⟨false, 7059952980⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_35B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 463381583420⟩, ⟨false, 193608926718⟩, ⟨false, 82772149747⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_35B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11181800391208425⟩, ⟨false, 10390045749771112⟩, ⟨false, 9711652367029917⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ ⟨195405357, 200000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨93457, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_35B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 49732043576744⟩, ⟨false, 27005592439189021⟩), (⟨false, 53780974794583⟩, ⟨false, 26977991505953267⟩), (⟨false, 57815454296438⟩, ⟨false, 26950439026709906⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4025804154125230⟩, ⟨false, 76571717539669193⟩), (⟨false, 4183656792125474⟩, ⟨false, 74657943261525620⟩), (⟨false, 4323752289127663⟩, ⟨false, 72819086894175530⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4062113517140105⟩, ⟨false, 15127874235777658⟩), (⟨false, 3916766691562839⟩, ⟨false, 13583616914738080⟩), (⟨false, 3756733368167997⟩, ⟨false, 12203812579287151⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2590213471244336⟩, ⟨false, 4326874822431343⟩), (⟨false, 2254995146437781⟩, ⟨false, 3529059770830100⟩), (⟨false, 1954031884444999⟩, ⟨false, 2881242127517591⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 958640191372590⟩, ⟨false, 844789209821699⟩), (⟨false, 729732550621623⟩, ⟨false, 606790551658917⟩), (⟨false, 553365852106001⟩, ⟨false, 436506176677412⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 61993918904422⟩, ⟨false, 35296872569060⟩, ⟨false, 20189024803791⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 65089123701⟩, ⟨false, 21361723552⟩, ⟨false, 7059952980⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 463381583420⟩, ⟨false, 193608926718⟩, ⟨false, 82772149747⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11181800391208425⟩, ⟨false, 10390045749771112⟩, ⟨false, 9711652367029917⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_19B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ ⟨195405357, 200000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2360061202085638160⟩ ⟨93457, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_35B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_19B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_35B0.lowPanels) (congrArg₂ List.append supOwnB0_19B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_35B0.lowPanels) (congrArg₂ List.append supOwnB0_19B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_35B0.lowPanels) (congrArg₂ List.append supOwnB0_19B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_35B0.lowPanels) (congrArg₂ List.append supOwnB0_19B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_35B0.lowPanels) (congrArg₂ List.append supOwnB0_19B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_35B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_35B0.highPanels) (congrArg₂ List.append supOwnB0_19B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_35B0.highPanels) (congrArg₂ List.append supOwnB0_19B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_35B0.highPanels) (congrArg₂ List.append supOwnB0_19B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_35B0.highPanels) (congrArg₂ List.append supOwnB0_19B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1466804384236061069⟩, ⟨false, 1466804384236061069⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_35B0.highPanels)) = [])))))))))
    supOwnB0_19B0_fin

private theorem supOwnB0_19G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨213, 200⟩ ⟨107, 100⟩ ⟨23, 10⟩ ⟨195405357, 200000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2360061202085638160⟩ Data.Finite15To19.supOwnB0_35G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_19G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_35B0] at hsc
  cases hsc with
  | head => exact supOwnB0_19B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_19Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_19Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_19_head supOwnB0_19_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_35G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_19G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_20_dbase :
    computeStripDBaseHi supOwnB0_20Strip.rhoLo supOwnB0_20Strip.rhoHi supOwnB0_20Strip.R
      supOwnB0_20Strip.bRhoHiHi supOwnB0_20Strip.bRhoLoHi supOwnB0_20Strip.sRhoLo = some ⟨false, 2363965433563330199⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_20Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_20G0_head :
    checkSupportHGroupHeader ⟨43, 40⟩ Data.Finite15To19.supOwnB0_36G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_20B0_bds :
    computeSubcellBounds ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ⟨487706583, 500000000⟩ ⟨false, 2363965433563330199⟩ ⟨93023, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_36B0 =
      some (⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩, ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩, ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩, ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_36B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 51504622363340⟩, ⟨false, 27005592439189021⟩), (⟨false, 55697870584704⟩, ⟨false, 26977991505953267⟩), (⟨false, 59876152390558⟩, ⟨false, 26950439026709906⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_36B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4156451718837289⟩, ⟨false, 76571717539669193⟩), (⟨false, 4319556491706513⟩, ⟨false, 74657943261525620⟩), (⟨false, 4464336173280968⟩, ⟨false, 72819086894175530⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_36B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4175882213184637⟩, ⟨false, 15127874235777658⟩), (⟨false, 4026618695678394⟩, ⟨false, 13583616914738080⟩), (⟨false, 3862241676773215⟩, ⟨false, 12203812579287151⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_36B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2651062727930907⟩, ⟨false, 4326874822431343⟩), (⟨false, 2308127106990645⟩, ⟨false, 3529059770830100⟩), (⟨false, 2000201998148516⟩, ⟨false, 2881242127517591⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_36B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 983696505662485⟩, ⟨false, 844789209821699⟩), (⟨false, 749047973795877⟩, ⟨false, 606790551658917⟩), (⟨false, 568190488649492⟩, ⟨false, 436506176677412⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_36B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 63515507025550⟩, ⟨false, 36212797876476⟩, ⟨false, 20741330535458⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_36B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 78880457185⟩, ⟨false, 26118311334⟩, ⟨false, 8704884182⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_36B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 541034615680⟩, ⟨false, 227588103020⟩, ⟨false, 97826069310⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_36B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11461081132195714⟩, ⟨false, 10652146804772538⟩, ⟨false, 9959620248666859⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ⟨487706583, 500000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨93023, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_36B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 51504622363340⟩, ⟨false, 27005592439189021⟩), (⟨false, 55697870584704⟩, ⟨false, 26977991505953267⟩), (⟨false, 59876152390558⟩, ⟨false, 26950439026709906⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4156451718837289⟩, ⟨false, 76571717539669193⟩), (⟨false, 4319556491706513⟩, ⟨false, 74657943261525620⟩), (⟨false, 4464336173280968⟩, ⟨false, 72819086894175530⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4175882213184637⟩, ⟨false, 15127874235777658⟩), (⟨false, 4026618695678394⟩, ⟨false, 13583616914738080⟩), (⟨false, 3862241676773215⟩, ⟨false, 12203812579287151⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2651062727930907⟩, ⟨false, 4326874822431343⟩), (⟨false, 2308127106990645⟩, ⟨false, 3529059770830100⟩), (⟨false, 2000201998148516⟩, ⟨false, 2881242127517591⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 983696505662485⟩, ⟨false, 844789209821699⟩), (⟨false, 749047973795877⟩, ⟨false, 606790551658917⟩), (⟨false, 568190488649492⟩, ⟨false, 436506176677412⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 63515507025550⟩, ⟨false, 36212797876476⟩, ⟨false, 20741330535458⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 78880457185⟩, ⟨false, 26118311334⟩, ⟨false, 8704884182⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 541034615680⟩, ⟨false, 227588103020⟩, ⟨false, 97826069310⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 11461081132195714⟩, ⟨false, 10652146804772538⟩, ⟨false, 9959620248666859⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_20B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ⟨487706583, 500000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2363965433563330199⟩ ⟨93023, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_36B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_20B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_36B0.lowPanels) (congrArg₂ List.append supOwnB0_20B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_36B0.lowPanels) (congrArg₂ List.append supOwnB0_20B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_36B0.lowPanels) (congrArg₂ List.append supOwnB0_20B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_36B0.lowPanels) (congrArg₂ List.append supOwnB0_20B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_36B0.lowPanels) (congrArg₂ List.append supOwnB0_20B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_36B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_36B0.highPanels) (congrArg₂ List.append supOwnB0_20B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_36B0.highPanels) (congrArg₂ List.append supOwnB0_20B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_36B0.highPanels) (congrArg₂ List.append supOwnB0_20B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_36B0.highPanels) (congrArg₂ List.append supOwnB0_20B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1489224589923862075⟩, ⟨false, 1489224589923862075⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_36B0.highPanels)) = [])))))))))
    supOwnB0_20B0_fin

private theorem supOwnB0_20G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨107, 100⟩ ⟨43, 40⟩ ⟨23, 10⟩ ⟨487706583, 500000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2363965433563330199⟩ Data.Finite15To19.supOwnB0_36G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_20G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_36B0] at hsc
  cases hsc with
  | head => exact supOwnB0_20B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_20Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_20Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_20_head supOwnB0_20_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_36G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_20G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen.Data.Finite12To14
