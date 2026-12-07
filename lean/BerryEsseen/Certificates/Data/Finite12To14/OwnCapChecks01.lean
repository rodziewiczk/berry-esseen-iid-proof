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

private theorem supOwnB0_07_dbase :
    computeStripDBaseHi supOwnB0_07Strip.rhoLo supOwnB0_07Strip.rhoHi supOwnB0_07Strip.R
      supOwnB0_07Strip.bRhoHiHi supOwnB0_07Strip.bRhoLoHi supOwnB0_07Strip.sRhoLo = some ⟨false, 2327044291440701596⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_07Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_07G0_head :
    checkSupportHGroupHeader ⟨411, 400⟩ Data.Finite15To19.supOwnB0_14G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_07B0_bds :
    computeSubcellBounds ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ ⟨49544459, 50000000⟩ ⟨false, 2327044291440701596⟩ ⟨97323, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_14B0 =
      some (⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩, ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩, ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩, ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_14B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 31705577276215⟩, ⟨false, 27001301777370110⟩), (⟨false, 34286065590547⟩, ⟨false, 26973351502854169⟩), (⟨false, 36857218287000⟩, ⟨false, 26945450927614300⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_14B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2727954974259612⟩, ⟨false, 76269363205728195⟩), (⟨false, 2831826935366721⟩, ⟨false, 74343335111667294⟩), (⟨false, 2923485386616952⟩, ⟨false, 72493558715207534⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_14B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2958201627956664⟩, ⟨false, 14876400643845615⟩), (⟨false, 2846509264561067⟩, ⟨false, 13340435913501299⟩), (⟨false, 2724677235764500⟩, ⟨false, 11969900665829846⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_14B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1961061415895667⟩, ⟨false, 4191751591958054⟩), (⟨false, 1702205470388082⟩, ⟨false, 3410409068974087⟩), (⟨false, 1470729642263785⟩, ⟨false, 2777559000470082⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_14B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 710484062057030⟩, ⟨false, 802380935656097⟩), (⟨false, 536861525974684⟩, ⟨false, 574011296958126⟩), (⟨false, 404183057680048⟩, ⟨false, 411277773982321⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_14B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 45220348468154⟩, ⟨false, 25245135363633⟩, ⟨false, 14158420437544⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_14B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 10182301592⟩, ⟨false, 3034135370⟩, ⟨false, 909835751⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_14B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 151193569886⟩, ⟨false, 62190375466⟩, ⟨false, 26517995773⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_14B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9847521216972488⟩, ⟨false, 9138458305045210⟩, ⟨false, 8527398300625847⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ ⟨49544459, 50000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨97323, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_14B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 31705577276215⟩, ⟨false, 27001301777370110⟩), (⟨false, 34286065590547⟩, ⟨false, 26973351502854169⟩), (⟨false, 36857218287000⟩, ⟨false, 26945450927614300⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2727954974259612⟩, ⟨false, 76269363205728195⟩), (⟨false, 2831826935366721⟩, ⟨false, 74343335111667294⟩), (⟨false, 2923485386616952⟩, ⟨false, 72493558715207534⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2958201627956664⟩, ⟨false, 14876400643845615⟩), (⟨false, 2846509264561067⟩, ⟨false, 13340435913501299⟩), (⟨false, 2724677235764500⟩, ⟨false, 11969900665829846⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1961061415895667⟩, ⟨false, 4191751591958054⟩), (⟨false, 1702205470388082⟩, ⟨false, 3410409068974087⟩), (⟨false, 1470729642263785⟩, ⟨false, 2777559000470082⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 710484062057030⟩, ⟨false, 802380935656097⟩), (⟨false, 536861525974684⟩, ⟨false, 574011296958126⟩), (⟨false, 404183057680048⟩, ⟨false, 411277773982321⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 45220348468154⟩, ⟨false, 25245135363633⟩, ⟨false, 14158420437544⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 10182301592⟩, ⟨false, 3034135370⟩, ⟨false, 909835751⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 151193569886⟩, ⟨false, 62190375466⟩, ⟨false, 26517995773⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9847521216972488⟩, ⟨false, 9138458305045210⟩, ⟨false, 8527398300625847⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_07B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ ⟨49544459, 50000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2327044291440701596⟩ ⟨97323, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_14B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_07B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_14B0.lowPanels) (congrArg₂ List.append supOwnB0_07B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_14B0.lowPanels) (congrArg₂ List.append supOwnB0_07B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_14B0.lowPanels) (congrArg₂ List.append supOwnB0_07B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_14B0.lowPanels) (congrArg₂ List.append supOwnB0_07B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_14B0.lowPanels) (congrArg₂ List.append supOwnB0_07B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_14B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_14B0.highPanels) (congrArg₂ List.append supOwnB0_07B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_14B0.highPanels) (congrArg₂ List.append supOwnB0_07B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_14B0.highPanels) (congrArg₂ List.append supOwnB0_07B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_14B0.highPanels) (congrArg₂ List.append supOwnB0_07B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_14B0.highPanels)) = [])))))))))
    supOwnB0_07B0_fin

private theorem supOwnB0_07G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨41, 40⟩ ⟨411, 400⟩ ⟨23, 10⟩ ⟨49544459, 50000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2327044291440701596⟩ Data.Finite15To19.supOwnB0_14G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_07G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_14B0] at hsc
  cases hsc with
  | head => exact supOwnB0_07B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_07Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_07Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_07_head supOwnB0_07_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_14G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_07G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_08_dbase :
    computeStripDBaseHi supOwnB0_08Strip.rhoLo supOwnB0_08Strip.rhoHi supOwnB0_08Strip.R
      supOwnB0_08Strip.bRhoHiHi supOwnB0_08Strip.bRhoLoHi supOwnB0_08Strip.sRhoLo = some ⟨false, 2328978044022282990⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_08Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_08G0_head :
    checkSupportHGroupHeader ⟨103, 100⟩ Data.Finite15To19.supOwnB0_16G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_08B0_bds :
    computeSubcellBounds ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ ⟨990066443, 1000000000⟩ ⟨false, 2328978044022282990⟩ ⟨97087, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_16B0 =
      some (⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩, ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩, ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩, ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_16B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 33109566530768⟩, ⟨false, 27001301777370110⟩), (⟨false, 35804329364314⟩, ⟨false, 26973351502854169⟩), (⟨false, 38489343955672⟩, ⟨false, 26945450927614300⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_16B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2824506173832469⟩, ⟨false, 76269373485456498⟩), (⟨false, 2932297546553169⟩, ⟨false, 74343344809942431⟩), (⟨false, 3027465105008489⟩, ⟨false, 72493567864918291⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_16B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3035005069845907⟩, ⟨false, 14876400643845615⟩), (⟨false, 2920528128786566⟩, ⟨false, 13340435913501299⟩), (⟨false, 2795638351183943⟩, ⟨false, 11969900665829846⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_16B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2002122565461166⟩, ⟨false, 4191751591958054⟩), (⟨false, 1737908066696328⟩, ⟨false, 3410409068974087⟩), (⟨false, 1501626071926652⟩, ⟨false, 2777559000470082⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_16B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 724074351435495⟩, ⟨false, 802380935656097⟩), (⟨false, 547230486543113⟩, ⟨false, 574011296958126⟩), (⟨false, 412061905868778⟩, ⟨false, 411277773982321⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_16B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 45786259689608⟩, ⟨false, 25579457428711⟩, ⟨false, 14356271917360⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_16B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 11247651938⟩, ⟨false, 3369772607⟩, ⟨false, 1016123240⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_16B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 163072855372⟩, ⟨false, 67340581135⟩, ⟨false, 28796108691⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_16B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9963787666949661⟩, ⟨false, 9249562538651961⟩, ⟨false, 8634100784987554⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ ⟨990066443, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨97087, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_16B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 33109566530768⟩, ⟨false, 27001301777370110⟩), (⟨false, 35804329364314⟩, ⟨false, 26973351502854169⟩), (⟨false, 38489343955672⟩, ⟨false, 26945450927614300⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2824506173832469⟩, ⟨false, 76269373485456498⟩), (⟨false, 2932297546553169⟩, ⟨false, 74343344809942431⟩), (⟨false, 3027465105008489⟩, ⟨false, 72493567864918291⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3035005069845907⟩, ⟨false, 14876400643845615⟩), (⟨false, 2920528128786566⟩, ⟨false, 13340435913501299⟩), (⟨false, 2795638351183943⟩, ⟨false, 11969900665829846⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2002122565461166⟩, ⟨false, 4191751591958054⟩), (⟨false, 1737908066696328⟩, ⟨false, 3410409068974087⟩), (⟨false, 1501626071926652⟩, ⟨false, 2777559000470082⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 724074351435495⟩, ⟨false, 802380935656097⟩), (⟨false, 547230486543113⟩, ⟨false, 574011296958126⟩), (⟨false, 412061905868778⟩, ⟨false, 411277773982321⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 45786259689608⟩, ⟨false, 25579457428711⟩, ⟨false, 14356271917360⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 11247651938⟩, ⟨false, 3369772607⟩, ⟨false, 1016123240⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 163072855372⟩, ⟨false, 67340581135⟩, ⟨false, 28796108691⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9963787666949661⟩, ⟨false, 9249562538651961⟩, ⟨false, 8634100784987554⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_08B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ ⟨990066443, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2328978044022282990⟩ ⟨97087, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_16B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_08B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_16B0.lowPanels) (congrArg₂ List.append supOwnB0_08B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_16B0.lowPanels) (congrArg₂ List.append supOwnB0_08B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_16B0.lowPanels) (congrArg₂ List.append supOwnB0_08B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_16B0.lowPanels) (congrArg₂ List.append supOwnB0_08B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_16B0.lowPanels) (congrArg₂ List.append supOwnB0_08B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_16B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_16B0.highPanels) (congrArg₂ List.append supOwnB0_08B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_16B0.highPanels) (congrArg₂ List.append supOwnB0_08B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_16B0.highPanels) (congrArg₂ List.append supOwnB0_08B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_16B0.highPanels) (congrArg₂ List.append supOwnB0_08B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_16B0.highPanels)) = [])))))))))
    supOwnB0_08B0_fin

private theorem supOwnB0_08G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨411, 400⟩ ⟨103, 100⟩ ⟨23, 10⟩ ⟨990066443, 1000000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2328978044022282990⟩ Data.Finite15To19.supOwnB0_16G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_08G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_16B0] at hsc
  cases hsc with
  | head => exact supOwnB0_08B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_08Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_08Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_08_head supOwnB0_08_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_16G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_08G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_09_dbase :
    computeStripDBaseHi supOwnB0_09Strip.rhoLo supOwnB0_09Strip.rhoHi supOwnB0_09Strip.R
      supOwnB0_09Strip.bRhoHiHi supOwnB0_09Strip.bRhoLoHi supOwnB0_09Strip.sRhoLo = some ⟨false, 2330912853832884108⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_09Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_09G0_head :
    checkSupportHGroupHeader ⟨413, 400⟩ Data.Finite15To19.supOwnB0_18G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_09B0_bds :
    computeSubcellBounds ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ ⟨989244623, 1000000000⟩ ⟨false, 2330912853832884108⟩ ⟨24213, 25000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_18B0 =
      some (⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩, ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩, ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩, ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_18B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 34458214080954⟩, ⟨false, 27001301777370110⟩), (⟨false, 37262746836879⟩, ⟨false, 26973351502854169⟩), (⟨false, 40057134962802⟩, ⟨false, 26945450927614300⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_18B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2918021776746233⟩, ⟨false, 76269373485456498⟩), (⟨false, 3029574146579472⟩, ⟨false, 74343344809942431⟩), (⟨false, 3128097796071141⟩, ⟨false, 72493567864918291⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_18B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3110419270976750⟩, ⟨false, 14876400643845615⟩), (⟨false, 2993218336845811⟩, ⟨false, 13340435913501299⟩), (⟨false, 2865335354035743⟩, ⟨false, 11969900665829846⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_18B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2042416206180780⟩, ⟨false, 4191751591958054⟩), (⟨false, 1772940200805279⟩, ⟨false, 3410409068974087⟩), (⟨false, 1531939417081057⟩, ⟨false, 2777559000470082⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_18B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 737535190099632⟩, ⟨false, 802380935656097⟩), (⟨false, 557504173170036⟩, ⟨false, 574011296958126⟩), (⟨false, 419870898528569⟩, ⟨false, 411277773982321⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_18B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 46359403680675⟩, ⟨false, 25918270230975⟩, ⟨false, 14556911405572⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_18B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 12419835806⟩, ⟨false, 3740676968⟩, ⟨false, 1134122889⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_18B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 178337251330⟩, ⟨false, 73459314419⟩, ⟨false, 31313230839⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_18B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10081126731394414⟩, ⟨false, 9361632678364256⟩, ⟨false, 8741696623922202⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ ⟨989244623, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨24213, 25000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_18B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 34458214080954⟩, ⟨false, 27001301777370110⟩), (⟨false, 37262746836879⟩, ⟨false, 26973351502854169⟩), (⟨false, 40057134962802⟩, ⟨false, 26945450927614300⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2918021776746233⟩, ⟨false, 76269373485456498⟩), (⟨false, 3029574146579472⟩, ⟨false, 74343344809942431⟩), (⟨false, 3128097796071141⟩, ⟨false, 72493567864918291⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3110419270976750⟩, ⟨false, 14876400643845615⟩), (⟨false, 2993218336845811⟩, ⟨false, 13340435913501299⟩), (⟨false, 2865335354035743⟩, ⟨false, 11969900665829846⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2042416206180780⟩, ⟨false, 4191751591958054⟩), (⟨false, 1772940200805279⟩, ⟨false, 3410409068974087⟩), (⟨false, 1531939417081057⟩, ⟨false, 2777559000470082⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 737535190099632⟩, ⟨false, 802380935656097⟩), (⟨false, 557504173170036⟩, ⟨false, 574011296958126⟩), (⟨false, 419870898528569⟩, ⟨false, 411277773982321⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 46359403680675⟩, ⟨false, 25918270230975⟩, ⟨false, 14556911405572⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 12419835806⟩, ⟨false, 3740676968⟩, ⟨false, 1134122889⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 178337251330⟩, ⟨false, 73459314419⟩, ⟨false, 31313230839⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10081126731394414⟩, ⟨false, 9361632678364256⟩, ⟨false, 8741696623922202⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_09B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ ⟨989244623, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2330912853832884108⟩ ⟨24213, 25000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_18B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_09B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_18B0.lowPanels) (congrArg₂ List.append supOwnB0_09B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_18B0.lowPanels) (congrArg₂ List.append supOwnB0_09B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_18B0.lowPanels) (congrArg₂ List.append supOwnB0_09B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_18B0.lowPanels) (congrArg₂ List.append supOwnB0_09B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_18B0.lowPanels) (congrArg₂ List.append supOwnB0_09B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_18B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_18B0.highPanels) (congrArg₂ List.append supOwnB0_09B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_18B0.highPanels) (congrArg₂ List.append supOwnB0_09B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_18B0.highPanels) (congrArg₂ List.append supOwnB0_09B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_18B0.highPanels) (congrArg₂ List.append supOwnB0_09B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_18B0.highPanels)) = [])))))))))
    supOwnB0_09B0_fin

private theorem supOwnB0_09G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨103, 100⟩ ⟨413, 400⟩ ⟨23, 10⟩ ⟨989244623, 1000000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2330912853832884108⟩ Data.Finite15To19.supOwnB0_18G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_09G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_18B0] at hsc
  cases hsc with
  | head => exact supOwnB0_09B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_09Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_09Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_09_head supOwnB0_09_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_18G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_09G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_10_dbase :
    computeStripDBaseHi supOwnB0_10Strip.rhoLo supOwnB0_10Strip.rhoHi supOwnB0_10Strip.R
      supOwnB0_10Strip.bRhoHiHi supOwnB0_10Strip.bRhoLoHi supOwnB0_10Strip.sRhoLo = some ⟨false, 2333817049267930700⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_10Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_10G0_head :
    checkSupportHGroupHeader ⟨829, 800⟩ Data.Finite15To19.supOwnB0_21G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_10B0_bds :
    computeSubcellBounds ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ ⟨988013611, 1000000000⟩ ⟨false, 2333817049267930700⟩ ⟨96501, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_21B0 =
      some (⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩, ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩, ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩, ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_21B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 36391234971079⟩, ⟨false, 27001301777370110⟩), (⟨false, 39353100865537⟩, ⟨false, 26973351502854169⟩), (⟨false, 42304253918400⟩, ⟨false, 26945450927614300⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_21B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3053753802315302⟩, ⟨false, 76269373485456498⟩), (⟨false, 3170746917876833⟩, ⟨false, 74343344809942431⟩), (⟨false, 3274122409465457⟩, ⟨false, 72493567864918291⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_21B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3220009505536985⟩, ⟨false, 14876400643845615⟩), (⟨false, 3098872491375972⟩, ⟨false, 13340435913501299⟩), (⟨false, 2966660685660221⟩, ⟨false, 11969900665829846⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_21B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2101514849210777⟩, ⟨false, 4191751591958054⟩), (⟨false, 1824316357604592⟩, ⟨false, 3410409068974087⟩), (⟨false, 1576390218971345⟩, ⟨false, 2777559000470082⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_21B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 757500988024484⟩, ⟨false, 802380935656097⟩), (⟨false, 572749132552628⟩, ⟨false, 574011296958126⟩), (⟨false, 431463269214981⟩, ⟨false, 411277773982321⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_21B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 47232893900720⟩, ⟨false, 26435047269910⟩, ⟨false, 14863187080963⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_21B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 14408713483⟩, ⟨false, 4372768769⟩, ⟨false, 1336215564⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_21B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 200439685689⟩, ⟨false, 82800125307⟩, ⟨false, 35347107963⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_21B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10259264650263632⟩, ⟨false, 9531638193097772⟩, ⟨false, 8904831132801299⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ ⟨988013611, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨96501, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_21B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 36391234971079⟩, ⟨false, 27001301777370110⟩), (⟨false, 39353100865537⟩, ⟨false, 26973351502854169⟩), (⟨false, 42304253918400⟩, ⟨false, 26945450927614300⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3053753802315302⟩, ⟨false, 76269373485456498⟩), (⟨false, 3170746917876833⟩, ⟨false, 74343344809942431⟩), (⟨false, 3274122409465457⟩, ⟨false, 72493567864918291⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3220009505536985⟩, ⟨false, 14876400643845615⟩), (⟨false, 3098872491375972⟩, ⟨false, 13340435913501299⟩), (⟨false, 2966660685660221⟩, ⟨false, 11969900665829846⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2101514849210777⟩, ⟨false, 4191751591958054⟩), (⟨false, 1824316357604592⟩, ⟨false, 3410409068974087⟩), (⟨false, 1576390218971345⟩, ⟨false, 2777559000470082⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 757500988024484⟩, ⟨false, 802380935656097⟩), (⟨false, 572749132552628⟩, ⟨false, 574011296958126⟩), (⟨false, 431463269214981⟩, ⟨false, 411277773982321⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 47232893900720⟩, ⟨false, 26435047269910⟩, ⟨false, 14863187080963⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 14408713483⟩, ⟨false, 4372768769⟩, ⟨false, 1336215564⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 200439685689⟩, ⟨false, 82800125307⟩, ⟨false, 35347107963⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10259264650263632⟩, ⟨false, 9531638193097772⟩, ⟨false, 8904831132801299⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_10B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ ⟨988013611, 1000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2333817049267930700⟩ ⟨96501, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_21B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_10B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_21B0.lowPanels) (congrArg₂ List.append supOwnB0_10B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_21B0.lowPanels) (congrArg₂ List.append supOwnB0_10B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_21B0.lowPanels) (congrArg₂ List.append supOwnB0_10B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_21B0.lowPanels) (congrArg₂ List.append supOwnB0_10B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_21B0.lowPanels) (congrArg₂ List.append supOwnB0_10B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_21B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_21B0.highPanels) (congrArg₂ List.append supOwnB0_10B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_21B0.highPanels) (congrArg₂ List.append supOwnB0_10B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_21B0.highPanels) (congrArg₂ List.append supOwnB0_10B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_21B0.highPanels) (congrArg₂ List.append supOwnB0_10B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_21B0.highPanels)) = [])))))))))
    supOwnB0_10B0_fin

private theorem supOwnB0_10G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨413, 400⟩ ⟨829, 800⟩ ⟨23, 10⟩ ⟨988013611, 1000000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2333817049267930700⟩ Data.Finite15To19.supOwnB0_21G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_10G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_21B0] at hsc
  cases hsc with
  | head => exact supOwnB0_10B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_10Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_10Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_10_head supOwnB0_10_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_21G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_10G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_11_dbase :
    computeStripDBaseHi supOwnB0_11Strip.rhoLo supOwnB0_11Strip.rhoHi supOwnB0_11Strip.R
      supOwnB0_11Strip.bRhoHiHi supOwnB0_11Strip.bRhoLoHi supOwnB0_11Strip.sRhoLo = some ⟨false, 2336723616262512270⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_11Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_11G0_head :
    checkSupportHGroupHeader ⟨26, 25⟩ Data.Finite15To19.supOwnB0_24G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_11B0_bds :
    computeSubcellBounds ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ⟨61674041, 62500000⟩ ⟨false, 2336723616262512270⟩ ⟨96153, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_24B0 =
      some (⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩, ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩, ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩, ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_24B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 38229930646769⟩, ⟨false, 27001301777370110⟩), (⟨false, 41341452242694⟩, ⟨false, 26973351502854169⟩), (⟨false, 44441720499130⟩, ⟨false, 26945450927614300⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_24B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3183331783172784⟩, ⟨false, 76269373485456498⟩), (⟨false, 3305516939236980⟩, ⟨false, 74343344809942431⟩), (⟨false, 3413522063776157⟩, ⟨false, 72493567864918291⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_24B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3323792846458337⟩, ⟨false, 14876400643845615⟩), (⟨false, 3198985460085414⟩, ⟨false, 13340435913501299⟩), (⟨false, 3062725971567702⟩, ⟨false, 11969900665829846⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_24B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2159121653300846⟩, ⟨false, 4191751591958054⟩), (⟨false, 1874389548872147⟩, ⟨false, 3410409068974087⟩), (⟨false, 1619708042241450⟩, ⟨false, 2777559000470082⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_24B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 777217686220909⟩, ⟨false, 802380935656097⟩), (⟨false, 587811649066146⟩, ⟨false, 574011296958126⟩), (⟨false, 442922553621079⟩, ⟨false, 411277773982321⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_24B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 48123217663083⟩, ⟨false, 26962290417955⟩, ⟨false, 15175969301114⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_24B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 16715763168⟩, ⟨false, 5109772951⟩, ⟨false, 1573179862⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_24B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 225433344657⟩, ⟨false, 93375275618⟩, ⟨false, 39913559860⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_24B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10440145536863330⟩, ⟨false, 9704069409777176⟩, ⟨false, 9070164393920633⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ⟨61674041, 62500000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨96153, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_24B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 38229930646769⟩, ⟨false, 27001301777370110⟩), (⟨false, 41341452242694⟩, ⟨false, 26973351502854169⟩), (⟨false, 44441720499130⟩, ⟨false, 26945450927614300⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3183331783172784⟩, ⟨false, 76269373485456498⟩), (⟨false, 3305516939236980⟩, ⟨false, 74343344809942431⟩), (⟨false, 3413522063776157⟩, ⟨false, 72493567864918291⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3323792846458337⟩, ⟨false, 14876400643845615⟩), (⟨false, 3198985460085414⟩, ⟨false, 13340435913501299⟩), (⟨false, 3062725971567702⟩, ⟨false, 11969900665829846⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2159121653300846⟩, ⟨false, 4191751591958054⟩), (⟨false, 1874389548872147⟩, ⟨false, 3410409068974087⟩), (⟨false, 1619708042241450⟩, ⟨false, 2777559000470082⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 777217686220909⟩, ⟨false, 802380935656097⟩), (⟨false, 587811649066146⟩, ⟨false, 574011296958126⟩), (⟨false, 442922553621079⟩, ⟨false, 411277773982321⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 48123217663083⟩, ⟨false, 26962290417955⟩, ⟨false, 15175969301114⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 16715763168⟩, ⟨false, 5109772951⟩, ⟨false, 1573179862⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 225433344657⟩, ⟨false, 93375275618⟩, ⟨false, 39913559860⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10440145536863330⟩, ⟨false, 9704069409777176⟩, ⟨false, 9070164393920633⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_11B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ⟨61674041, 62500000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2336723616262512270⟩ ⟨96153, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_24B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_11B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_24B0.lowPanels) (congrArg₂ List.append supOwnB0_11B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_24B0.lowPanels) (congrArg₂ List.append supOwnB0_11B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_24B0.lowPanels) (congrArg₂ List.append supOwnB0_11B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_24B0.lowPanels) (congrArg₂ List.append supOwnB0_11B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_24B0.lowPanels) (congrArg₂ List.append supOwnB0_11B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_24B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_24B0.highPanels) (congrArg₂ List.append supOwnB0_11B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_24B0.highPanels) (congrArg₂ List.append supOwnB0_11B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_24B0.highPanels) (congrArg₂ List.append supOwnB0_11B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_24B0.highPanels) (congrArg₂ List.append supOwnB0_11B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1332283150109255031⟩, ⟨false, 1332283150109255031⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_24B0.highPanels)) = [])))))))))
    supOwnB0_11B0_fin

private theorem supOwnB0_11G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨829, 800⟩ ⟨26, 25⟩ ⟨23, 10⟩ ⟨61674041, 62500000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2336723616262512270⟩ Data.Finite15To19.supOwnB0_24G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_11G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_24B0] at hsc
  cases hsc with
  | head => exact supOwnB0_11B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_11Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_11Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_11_head supOwnB0_11_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_24G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_11G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_12_dbase :
    computeStripDBaseHi supOwnB0_12Strip.rhoLo supOwnB0_12Strip.rhoHi supOwnB0_12Strip.R
      supOwnB0_12Strip.bRhoHiHi supOwnB0_12Strip.bRhoLoHi supOwnB0_12Strip.sRhoLo = some ⟨false, 2338662643459977239⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_12Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_12G0_head :
    checkSupportHGroupHeader ⟨417, 400⟩ Data.Finite15To19.supOwnB0_26G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_12B0_bds :
    computeSubcellBounds ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ ⟨492983247, 500000000⟩ ⟨false, 2338662643459977239⟩ ⟨95923, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_26B0 =
      some (⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩, ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩, ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩, ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_26B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 39409703240986⟩, ⟨false, 27001301777370110⟩), (⟨false, 42617249313422⟩, ⟨false, 26973351502854169⟩), (⟨false, 45813195251244⟩, ⟨false, 26945450927614300⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_26B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3266405069605196⟩, ⟨false, 76269373485456498⟩), (⟨false, 3391921984049285⟩, ⟨false, 74343344809942431⟩), (⟨false, 3502898451178298⟩, ⟨false, 72493567864918291⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_26B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3390943827051948⟩, ⟨false, 14876400643845615⟩), (⟨false, 3263764304624686⟩, ⟨false, 13340435913501299⟩), (⟨false, 3124887464104653⟩, ⟨false, 11969900665829846⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_26B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2196755973441521⟩, ⟨false, 4191751591958054⟩), (⟨false, 1907099025501210⟩, ⟨false, 3410409068974087⟩), (⟨false, 1648001732521109⟩, ⟨false, 2777559000470082⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_26B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 790234591610789⟩, ⟨false, 802380935656097⟩), (⟨false, 597760168139750⟩, ⟨false, 574011296958126⟩), (⟨false, 450494326418871⟩, ⟨false, 411277773982321⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_26B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 48726295564052⟩, ⟨false, 27319714452625⟩, ⟨false, 15388178999919⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_26B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 18458085169⟩, ⟨false, 5668673318⟩, ⟨false, 1753667482⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_26B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 243594308892⟩, ⟨false, 101137334181⟩, ⟨false, 43291517638⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_26B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10562379448624744⟩, ⟨false, 9820466431054664⟩, ⟨false, 9181681891260893⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ ⟨492983247, 500000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨95923, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_26B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 39409703240986⟩, ⟨false, 27001301777370110⟩), (⟨false, 42617249313422⟩, ⟨false, 26973351502854169⟩), (⟨false, 45813195251244⟩, ⟨false, 26945450927614300⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3266405069605196⟩, ⟨false, 76269373485456498⟩), (⟨false, 3391921984049285⟩, ⟨false, 74343344809942431⟩), (⟨false, 3502898451178298⟩, ⟨false, 72493567864918291⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3390943827051948⟩, ⟨false, 14876400643845615⟩), (⟨false, 3263764304624686⟩, ⟨false, 13340435913501299⟩), (⟨false, 3124887464104653⟩, ⟨false, 11969900665829846⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2196755973441521⟩, ⟨false, 4191751591958054⟩), (⟨false, 1907099025501210⟩, ⟨false, 3410409068974087⟩), (⟨false, 1648001732521109⟩, ⟨false, 2777559000470082⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 790234591610789⟩, ⟨false, 802380935656097⟩), (⟨false, 597760168139750⟩, ⟨false, 574011296958126⟩), (⟨false, 450494326418871⟩, ⟨false, 411277773982321⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 48726295564052⟩, ⟨false, 27319714452625⟩, ⟨false, 15388178999919⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 18458085169⟩, ⟨false, 5668673318⟩, ⟨false, 1753667482⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 243594308892⟩, ⟨false, 101137334181⟩, ⟨false, 43291517638⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10562379448624744⟩, ⟨false, 9820466431054664⟩, ⟨false, 9181681891260893⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_12B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ ⟨492983247, 500000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2338662643459977239⟩ ⟨95923, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_26B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_12B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_26B0.lowPanels) (congrArg₂ List.append supOwnB0_12B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_26B0.lowPanels) (congrArg₂ List.append supOwnB0_12B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_26B0.lowPanels) (congrArg₂ List.append supOwnB0_12B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_26B0.lowPanels) (congrArg₂ List.append supOwnB0_12B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_26B0.lowPanels) (congrArg₂ List.append supOwnB0_12B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_26B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_26B0.highPanels) (congrArg₂ List.append supOwnB0_12B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_26B0.highPanels) (congrArg₂ List.append supOwnB0_12B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_26B0.highPanels) (congrArg₂ List.append supOwnB0_12B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_26B0.highPanels) (congrArg₂ List.append supOwnB0_12B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1343493252953155533⟩, ⟨false, 1343493252953155533⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_26B0.highPanels)) = [])))))))))
    supOwnB0_12B0_fin

private theorem supOwnB0_12G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨26, 25⟩ ⟨417, 400⟩ ⟨23, 10⟩ ⟨492983247, 500000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2338662643459977239⟩ Data.Finite15To19.supOwnB0_26G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_12G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_26B0] at hsc
  cases hsc with
  | head => exact supOwnB0_12B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_12Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_12Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_12_head supOwnB0_12_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_26G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_12G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_13_dbase :
    computeStripDBaseHi supOwnB0_13Strip.rhoLo supOwnB0_13Strip.rhoHi supOwnB0_13Strip.R
      supOwnB0_13Strip.bRhoHiHi supOwnB0_13Strip.bRhoLoHi supOwnB0_13Strip.sRhoLo = some ⟨false, 2340602724427697420⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13_head :
    checkSupportStripHeader [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_13Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_13G0_head :
    checkSupportHGroupHeader ⟨209, 200⟩ Data.Finite15To19.supOwnB0_27G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_13B0_bds :
    computeSubcellBounds ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ ⟨492574623, 500000000⟩ ⟨false, 2340602724427697420⟩ ⟨95693, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_27B0 =
      some (⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩, ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩, ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩, ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_low0 :
    evalSupportLowChunk16 [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_27B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 39790428997350⟩, ⟨false, 27005592439189021⟩), (⟨false, 43029948245874⟩, ⟨false, 26977991505953267⟩), (⟨false, 46257902288525⟩, ⟨false, 26950439026709906⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_low1 :
    evalSupportLowChunk16 [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_27B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3301323680461519⟩, ⟨false, 76571717539669193⟩), (⟨false, 3429986046097058⟩, ⟨false, 74657943261525620⟩), (⟨false, 3544033382883237⟩, ⟨false, 72819086894175530⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_low2 :
    evalSupportLowChunk16 [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_27B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3443938828200685⟩, ⟨false, 15127874235777658⟩), (⟨false, 3319731543184196⟩, ⟨false, 13583616914738080⟩), (⟨false, 3183171315731265⟩, ⟨false, 12203812579287151⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_low3 :
    evalSupportLowChunk16 [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_27B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2256277838318913⟩, ⟨false, 4326874822431343⟩), (⟨false, 1964110918892151⟩, ⟨false, 3529059770830100⟩), (⟨false, 1701847818462337⟩, ⟨false, 2881242127517591⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_low4 :
    evalSupportLowChunk16 [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_27B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 829548708645248⟩, ⟨false, 844789209821699⟩), (⟨false, 630425164764490⟩, ⟨false, 606790551658917⟩), (⟨false, 477298756059258⟩, ⟨false, 436506176677412⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_high0 :
    evalSupportHighChunk16 [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_27B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 54930487012007⟩, ⟨false, 31060526064756⟩, ⟨false, 17643810048155⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_high1 :
    evalSupportHighChunk16 [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_27B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 25452075577⟩, ⟨false, 8012064313⟩, ⟨false, 2540113154⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_high2 :
    evalSupportHighChunk16 [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_27B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 207206963767⟩, ⟨false, 84572483261⟩, ⟨false, 35610687482⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_high3 :
    evalSupportHighChunk16 [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_27B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9916493918650029⟩, ⟨false, 9194157239694852⟩, ⟨false, 8573009343068689⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_fin :
    checkSupportSubcellHeaderAndFinish [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ ⟨492574623, 500000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨95693, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_27B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 39790428997350⟩, ⟨false, 27005592439189021⟩), (⟨false, 43029948245874⟩, ⟨false, 26977991505953267⟩), (⟨false, 46257902288525⟩, ⟨false, 26950439026709906⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3301323680461519⟩, ⟨false, 76571717539669193⟩), (⟨false, 3429986046097058⟩, ⟨false, 74657943261525620⟩), (⟨false, 3544033382883237⟩, ⟨false, 72819086894175530⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3443938828200685⟩, ⟨false, 15127874235777658⟩), (⟨false, 3319731543184196⟩, ⟨false, 13583616914738080⟩), (⟨false, 3183171315731265⟩, ⟨false, 12203812579287151⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 2256277838318913⟩, ⟨false, 4326874822431343⟩), (⟨false, 1964110918892151⟩, ⟨false, 3529059770830100⟩), (⟨false, 1701847818462337⟩, ⟨false, 2881242127517591⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 829548708645248⟩, ⟨false, 844789209821699⟩), (⟨false, 630425164764490⟩, ⟨false, 606790551658917⟩), (⟨false, 477298756059258⟩, ⟨false, 436506176677412⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 54930487012007⟩, ⟨false, 31060526064756⟩, ⟨false, 17643810048155⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 25452075577⟩, ⟨false, 8012064313⟩, ⟨false, 2540113154⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 207206963767⟩, ⟨false, 84572483261⟩, ⟨false, 35610687482⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9916493918650029⟩, ⟨false, 9194157239694852⟩, ⟨false, 8573009343068689⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_13B0_ok :
    checkSupportSubcellSpec [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ ⟨492574623, 500000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2340602724427697420⟩ ⟨95693, 100000⟩ ⟨1, 1⟩ Data.Finite15To19.supOwnB0_27B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_13B0_bds supOwnCap12To14_a0_eq supOwnCap12To14_endN_eq supOwnCap12To14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_27B0.lowPanels) (congrArg₂ List.append supOwnB0_13B0_low0 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_27B0.lowPanels) (congrArg₂ List.append supOwnB0_13B0_low1 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_27B0.lowPanels) (congrArg₂ List.append supOwnB0_13B0_low2 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_27B0.lowPanels) (congrArg₂ List.append supOwnB0_13B0_low3 (Eq.trans (evalSupportLowChunks_step [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 Data.Finite15To19.supOwnB0_27B0.lowPanels) (congrArg₂ List.append supOwnB0_13B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 Data.Finite15To19.supOwnB0_27B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 Data.Finite15To19.supOwnB0_27B0.highPanels) (congrArg₂ List.append supOwnB0_13B0_high0 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 Data.Finite15To19.supOwnB0_27B0.highPanels) (congrArg₂ List.append supOwnB0_13B0_high1 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 Data.Finite15To19.supOwnB0_27B0.highPanels) (congrArg₂ List.append supOwnB0_13B0_high2 (Eq.trans (evalSupportHighChunks_step [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 Data.Finite15To19.supOwnB0_27B0.highPanels) (congrArg₂ List.append supOwnB0_13B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ Data.Finite15To19.supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1354703355797056034⟩, ⟨false, 1354703355797056034⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 Data.Finite15To19.supOwnB0_27B0.highPanels)) = [])))))))))
    supOwnB0_13B0_fin

private theorem supOwnB0_13G0_ok :
    checkSupportHGroupSpec [12, 13, 14] ⟨417, 400⟩ ⟨209, 200⟩ ⟨23, 10⟩ ⟨492574623, 500000000⟩ ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2340602724427697420⟩ Data.Finite15To19.supOwnB0_27G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_13G0_head ?_
  intro sc hsc
  change sc ∈ [Data.Finite15To19.supOwnB0_27B0] at hsc
  cases hsc with
  | head => exact supOwnB0_13B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_13Strip_ok :
    checkSupportStripSpec [12, 13, 14] ⟨1, 1024⟩ ⟨1047, 2500⟩ supOwnB0_13Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_13_head supOwnB0_13_dbase ?_
  intro grp hgrp
  change grp ∈ [Data.Finite15To19.supOwnB0_27G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_13G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen.Data.Finite12To14
