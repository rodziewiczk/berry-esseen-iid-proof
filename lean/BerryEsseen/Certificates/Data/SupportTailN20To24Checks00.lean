module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN20To24Data

/-!
# Bounded-Support Prawitz Upper-Tail Cover `20 ≤ n ≤ 24` on `[19/10, 13/2]` (`R = 2r + 5/2`) — Kernel Verification (Slice 00)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN20To24Sl00_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Sl00_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Sl00_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip00_dbase :
    computeStripDBaseHi supTailN20To24Strip00.rhoLo supTailN20To24Strip00.rhoHi supTailN20To24Strip00.R
      supTailN20To24Strip00.bRhoHiHi supTailN20To24Strip00.bRhoLoHi supTailN20To24Strip00.sRhoLo = some ⟨false, 3667711029160227149⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip00_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip00 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S00G0_head :
    checkSupportHGroupHeader ⟨327, 160⟩ supTailN20To24S00G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S00G0B0_bds :
    computeSubcellBounds ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ ⟨361448383, 500000000⟩ ⟨false, 3667711029160227149⟩
      ⟨48929, 100000⟩ ⟨1, 1⟩ supTailN20To24S00G0B0 =
      some (⟨⟨false, 3509204829647090484⟩, ⟨false, 3509204829647090484⟩⟩, ⟨⟨false, 10927556852421320555⟩, ⟨false, 10927556852421320555⟩⟩, ⟨⟨false, 117032239778126875⟩, ⟨false, 117032239778126875⟩⟩, ⟨⟨false, 367326810854458763⟩, ⟨false, 367326810854458763⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S00G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ supTailN20To24S00G0B0.c
      ⟨⟨false, 3509204829647090484⟩, ⟨false, 3509204829647090484⟩⟩ ⟨⟨false, 10927556852421320555⟩, ⟨false, 10927556852421320555⟩⟩ ⟨⟨false, 117032239778126875⟩, ⟨false, 117032239778126875⟩⟩ ⟨⟨false, 367326810854458763⟩, ⟨false, 367326810854458763⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4751, 51200⟩, [(⟨false, 4479348395486036⟩, ⟨false, 90213660392063326⟩), (⟨false, 4655116256387099⟩, ⟨false, 89728788876019169⟩), (⟨false, 4826926080987328⟩, ⟨false, 89248916327817817⟩), (⟨false, 4994860026885103⟩, ⟨false, 88773928838144551⟩), (⟨false, 5158989674566453⟩, ⟨false, 88303765823674083⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S00G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ supTailN20To24S00G0B0.c
      ⟨⟨false, 3509204829647090484⟩, ⟨false, 3509204829647090484⟩⟩ ⟨⟨false, 10927556852421320555⟩, ⟨false, 10927556852421320555⟩⟩ ⟨⟨false, 117032239778126875⟩, ⟨false, 117032239778126875⟩⟩ ⟨⟨false, 367326810854458763⟩, ⟨false, 367326810854458763⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S00G0B0.lowPanels =
      [some ⟨⟨4751, 51200⟩, ⟨471, 2048⟩, [(⟨false, 25044168334711209⟩, ⟨false, 49244347135801075⟩), (⟨false, 24849578537237210⟩, ⟨false, 47120173987895435⟩), (⟨false, 24614865376004593⟩, ⟨false, 45110515886974770⟩), (⟨false, 24346043425060183⟩, ⟨false, 43207988248761067⟩), (⟨false, 24048478921742313⟩, ⟨false, 41405744796193256⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S00G0B0_low2 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ supTailN20To24S00G0B0.c
      ⟨⟨false, 3509204829647090484⟩, ⟨false, 3509204829647090484⟩⟩ ⟨⟨false, 10927556852421320555⟩, ⟨false, 10927556852421320555⟩⟩ ⟨⟨false, 117032239778126875⟩, ⟨false, 117032239778126875⟩⟩ ⟨⟨false, 367326810854458763⟩, ⟨false, 367326810854458763⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supTailN20To24S00G0B0.lowPanels =
      [some ⟨⟨471, 2048⟩, ⟨29, 100⟩, [(⟨false, 7566404615827037⟩, ⟨false, 3315348843424721⟩), (⟨false, 6982007950039249⟩, ⟨false, 2895809628568968⟩), (⟨false, 6429357240680834⟩, ⟨false, 2530162382298356⟩), (⟨false, 5909395111064884⟩, ⟨false, 2211378219478711⟩), (⟨false, 5422320335319219⟩, ⟨false, 1933359040956136⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S00G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ supTailN20To24S00G0B0.c
      ⟨⟨false, 3509204829647090484⟩, ⟨false, 3509204829647090484⟩⟩ ⟨⟨false, 10927556852421320555⟩, ⟨false, 10927556852421320555⟩⟩ ⟨⟨false, 117032239778126875⟩, ⟨false, 117032239778126875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S00G0B0.highPanels =
      [some ⟨⟨29, 100⟩, ⟨71227, 128000⟩, [⟨false, 4265099670083436⟩, ⟨false, 3545308672545874⟩, ⟨false, 2950911350947319⟩, ⟨false, 2459361337023809⟩, ⟨false, 2052291201924864⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S00G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ supTailN20To24S00G0B0.c
      ⟨⟨false, 3509204829647090484⟩, ⟨false, 3509204829647090484⟩⟩ ⟨⟨false, 10927556852421320555⟩, ⟨false, 10927556852421320555⟩⟩ ⟨⟨false, 117032239778126875⟩, ⟨false, 117032239778126875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S00G0B0.highPanels =
      [some ⟨⟨71227, 128000⟩, ⟨7089, 8192⟩, [⟨false, 7106743865998612⟩, ⟨false, 6452137739396571⟩, ⟨false, 5873167230665382⟩, ⟨false, 5359239178137010⟩, ⟨false, 4901466217724596⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S00G0B0_high2 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ supTailN20To24S00G0B0.c
      ⟨⟨false, 3509204829647090484⟩, ⟨false, 3509204829647090484⟩⟩ ⟨⟨false, 10927556852421320555⟩, ⟨false, 10927556852421320555⟩⟩ ⟨⟨false, 117032239778126875⟩, ⟨false, 117032239778126875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supTailN20To24S00G0B0.highPanels =
      [some ⟨⟨7089, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7057184360587435⟩, ⟨false, 6927650220293390⟩, ⟨false, 6801362375933845⟩, ⟨false, 6678611687120271⟩, ⟨false, 6558941666294351⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ ⟨361448383, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨48929, 100000⟩ ⟨1, 1⟩ supTailN20To24S00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4751, 51200⟩, [(⟨false, 4479348395486036⟩, ⟨false, 90213660392063326⟩), (⟨false, 4655116256387099⟩, ⟨false, 89728788876019169⟩), (⟨false, 4826926080987328⟩, ⟨false, 89248916327817817⟩), (⟨false, 4994860026885103⟩, ⟨false, 88773928838144551⟩), (⟨false, 5158989674566453⟩, ⟨false, 88303765823674083⟩)]⟩,
      some ⟨⟨4751, 51200⟩, ⟨471, 2048⟩, [(⟨false, 25044168334711209⟩, ⟨false, 49244347135801075⟩), (⟨false, 24849578537237210⟩, ⟨false, 47120173987895435⟩), (⟨false, 24614865376004593⟩, ⟨false, 45110515886974770⟩), (⟨false, 24346043425060183⟩, ⟨false, 43207988248761067⟩), (⟨false, 24048478921742313⟩, ⟨false, 41405744796193256⟩)]⟩,
      some ⟨⟨471, 2048⟩, ⟨29, 100⟩, [(⟨false, 7566404615827037⟩, ⟨false, 3315348843424721⟩), (⟨false, 6982007950039249⟩, ⟨false, 2895809628568968⟩), (⟨false, 6429357240680834⟩, ⟨false, 2530162382298356⟩), (⟨false, 5909395111064884⟩, ⟨false, 2211378219478711⟩), (⟨false, 5422320335319219⟩, ⟨false, 1933359040956136⟩)]⟩]
      [some ⟨⟨29, 100⟩, ⟨71227, 128000⟩, [⟨false, 4265099670083436⟩, ⟨false, 3545308672545874⟩, ⟨false, 2950911350947319⟩, ⟨false, 2459361337023809⟩, ⟨false, 2052291201924864⟩]⟩,
      some ⟨⟨71227, 128000⟩, ⟨7089, 8192⟩, [⟨false, 7106743865998612⟩, ⟨false, 6452137739396571⟩, ⟨false, 5873167230665382⟩, ⟨false, 5359239178137010⟩, ⟨false, 4901466217724596⟩]⟩,
      some ⟨⟨7089, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7057184360587435⟩, ⟨false, 6927650220293390⟩, ⟨false, 6801362375933845⟩, ⟨false, 6678611687120271⟩, ⟨false, 6558941666294351⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S00G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ ⟨361448383, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3667711029160227149⟩ ⟨48929, 100000⟩ ⟨1, 1⟩ supTailN20To24S00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S00G0B0_bds supTailN20To24Sl00_a0_eq supTailN20To24Sl00_endN_eq supTailN20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ supTailN20To24S00G0B0.c ⟨⟨false, 3509204829647090484⟩, ⟨false, 3509204829647090484⟩⟩ ⟨⟨false, 10927556852421320555⟩, ⟨false, 10927556852421320555⟩⟩ ⟨⟨false, 117032239778126875⟩, ⟨false, 117032239778126875⟩⟩ ⟨⟨false, 367326810854458763⟩, ⟨false, 367326810854458763⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S00G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S00G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ supTailN20To24S00G0B0.c ⟨⟨false, 3509204829647090484⟩, ⟨false, 3509204829647090484⟩⟩ ⟨⟨false, 10927556852421320555⟩, ⟨false, 10927556852421320555⟩⟩ ⟨⟨false, 117032239778126875⟩, ⟨false, 117032239778126875⟩⟩ ⟨⟨false, 367326810854458763⟩, ⟨false, 367326810854458763⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S00G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S00G0B0_low1 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ supTailN20To24S00G0B0.c ⟨⟨false, 3509204829647090484⟩, ⟨false, 3509204829647090484⟩⟩ ⟨⟨false, 10927556852421320555⟩, ⟨false, 10927556852421320555⟩⟩ ⟨⟨false, 117032239778126875⟩, ⟨false, 117032239778126875⟩⟩ ⟨⟨false, 367326810854458763⟩, ⟨false, 367326810854458763⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supTailN20To24S00G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S00G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ supTailN20To24S00G0B0.c ⟨⟨false, 3509204829647090484⟩, ⟨false, 3509204829647090484⟩⟩ ⟨⟨false, 10927556852421320555⟩, ⟨false, 10927556852421320555⟩⟩ ⟨⟨false, 117032239778126875⟩, ⟨false, 117032239778126875⟩⟩ ⟨⟨false, 367326810854458763⟩, ⟨false, 367326810854458763⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supTailN20To24S00G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ supTailN20To24S00G0B0.c ⟨⟨false, 3509204829647090484⟩, ⟨false, 3509204829647090484⟩⟩ ⟨⟨false, 10927556852421320555⟩, ⟨false, 10927556852421320555⟩⟩ ⟨⟨false, 117032239778126875⟩, ⟨false, 117032239778126875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S00G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ supTailN20To24S00G0B0.c ⟨⟨false, 3509204829647090484⟩, ⟨false, 3509204829647090484⟩⟩ ⟨⟨false, 10927556852421320555⟩, ⟨false, 10927556852421320555⟩⟩ ⟨⟨false, 117032239778126875⟩, ⟨false, 117032239778126875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S00G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S00G0B0_high1 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ supTailN20To24S00G0B0.c ⟨⟨false, 3509204829647090484⟩, ⟨false, 3509204829647090484⟩⟩ ⟨⟨false, 10927556852421320555⟩, ⟨false, 10927556852421320555⟩⟩ ⟨⟨false, 117032239778126875⟩, ⟨false, 117032239778126875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supTailN20To24S00G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S00G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ supTailN20To24S00G0B0.c ⟨⟨false, 3509204829647090484⟩, ⟨false, 3509204829647090484⟩⟩ ⟨⟨false, 10927556852421320555⟩, ⟨false, 10927556852421320555⟩⟩ ⟨⟨false, 117032239778126875⟩, ⟨false, 117032239778126875⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supTailN20To24S00G0B0.highPanels))) = []))))))))
    supTailN20To24S00G0B0_fin

private theorem supTailN20To24S00G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨19, 10⟩ ⟨327, 160⟩ ⟨527, 80⟩ ⟨361448383, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3667711029160227149⟩ supTailN20To24S00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S00G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S00G0B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN20To24Strip00_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip00 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN20To24Strip00_head supTailN20To24Strip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN20To24S00G0] at hgrp
  cases hgrp with
  | head => exact supTailN20To24S00G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN20To24Strip01_dbase :
    computeStripDBaseHi supTailN20To24Strip01.rhoLo supTailN20To24Strip01.rhoHi supTailN20To24Strip01.R
      supTailN20To24Strip01.bRhoHiHi supTailN20To24Strip01.bRhoLoHi supTailN20To24Strip01.sRhoLo = some ⟨false, 3835968156347967806⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip01_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip01 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S01G0_head :
    checkSupportHGroupHeader ⟨35, 16⟩ supTailN20To24S01G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S01G0B0_bds :
    computeSubcellBounds ⟨327, 160⟩ ⟨35, 16⟩ ⟨55, 8⟩ ⟨347033421, 500000000⟩ ⟨false, 3835968156347967806⟩
      ⟨22857, 50000⟩ ⟨1, 1⟩ supTailN20To24S01G0B0 =
      some (⟨⟨false, 3674937295934324736⟩, ⟨false, 3674937295934324736⟩⟩, ⟨⟨false, 12665496131713168158⟩, ⟨false, 12665496131713168158⟩⟩, ⟨⟨false, 137819835342694604⟩, ⟨false, 137819835342694604⟩⟩, ⟨⟨false, 398616923785189242⟩, ⟨false, 398616923785189242⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S01G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨327, 160⟩ ⟨35, 16⟩ ⟨55, 8⟩ supTailN20To24S01G0B0.c
      ⟨⟨false, 3674937295934324736⟩, ⟨false, 3674937295934324736⟩⟩ ⟨⟨false, 12665496131713168158⟩, ⟨false, 12665496131713168158⟩⟩ ⟨⟨false, 137819835342694604⟩, ⟨false, 137819835342694604⟩⟩ ⟨⟨false, 398616923785189242⟩, ⟨false, 398616923785189242⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S01G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1081, 5120⟩, [(⟨false, 27264949545576706⟩, ⟨false, 142083056055686677⟩), (⟨false, 27512197871895381⟩, ⟨false, 139734144785654801⟩), (⟨false, 27711841889258311⟩, ⟨false, 137475322844438659⟩), (⟨false, 27868398124838493⟩, ⟨false, 135302037749350911⟩), (⟨false, 27985997195962166⟩, ⟨false, 133209981040103757⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S01G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨327, 160⟩ ⟨35, 16⟩ ⟨55, 8⟩ supTailN20To24S01G0B0.c
      ⟨⟨false, 3674937295934324736⟩, ⟨false, 3674937295934324736⟩⟩ ⟨⟨false, 12665496131713168158⟩, ⟨false, 12665496131713168158⟩⟩ ⟨⟨false, 137819835342694604⟩, ⟨false, 137819835342694604⟩⟩ ⟨⟨false, 398616923785189242⟩, ⟨false, 398616923785189242⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S01G0B0.lowPanels =
      [some ⟨⟨1081, 5120⟩, ⟨3, 10⟩, [(⟨false, 14363286153614059⟩, ⟨false, 7364226226620900⟩), (⟨false, 13545352439268649⟩, ⟨false, 6578007156909768⟩), (⟨false, 12757273897401310⟩, ⟨false, 5878716360464720⟩), (⟨false, 12002843199506236⟩, ⟨false, 5256397059892031⟩), (⟨false, 11286296787914862⟩, ⟨false, 4702272873599622⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S01G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨327, 160⟩ ⟨35, 16⟩ ⟨55, 8⟩ supTailN20To24S01G0B0.c
      ⟨⟨false, 3674937295934324736⟩, ⟨false, 3674937295934324736⟩⟩ ⟨⟨false, 12665496131713168158⟩, ⟨false, 12665496131713168158⟩⟩ ⟨⟨false, 137819835342694604⟩, ⟨false, 137819835342694604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S01G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨3009, 4096⟩, [⟨false, 8306248757341943⟩, ⟨false, 7062932261382679⟩, ⟨false, 6017999381118892⟩, ⟨false, 5138441381564781⟩, ⟨false, 4396910406679137⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S01G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨327, 160⟩ ⟨35, 16⟩ ⟨55, 8⟩ supTailN20To24S01G0B0.c
      ⟨⟨false, 3674937295934324736⟩, ⟨false, 3674937295934324736⟩⟩ ⟨⟨false, 12665496131713168158⟩, ⟨false, 12665496131713168158⟩⟩ ⟨⟨false, 137819835342694604⟩, ⟨false, 137819835342694604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S01G0B0.highPanels =
      [some ⟨⟨3009, 4096⟩, ⟨1023, 1024⟩, [⟨false, 13695671391195339⟩, ⟨false, 13132192010243393⟩, ⟨false, 12605969363358262⟩, ⟨false, 12114028963605272⟩, ⟨false, 11653659452263988⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S01G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨327, 160⟩ ⟨35, 16⟩ ⟨55, 8⟩ ⟨347033421, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨22857, 50000⟩ ⟨1, 1⟩ supTailN20To24S01G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1081, 5120⟩, [(⟨false, 27264949545576706⟩, ⟨false, 142083056055686677⟩), (⟨false, 27512197871895381⟩, ⟨false, 139734144785654801⟩), (⟨false, 27711841889258311⟩, ⟨false, 137475322844438659⟩), (⟨false, 27868398124838493⟩, ⟨false, 135302037749350911⟩), (⟨false, 27985997195962166⟩, ⟨false, 133209981040103757⟩)]⟩,
      some ⟨⟨1081, 5120⟩, ⟨3, 10⟩, [(⟨false, 14363286153614059⟩, ⟨false, 7364226226620900⟩), (⟨false, 13545352439268649⟩, ⟨false, 6578007156909768⟩), (⟨false, 12757273897401310⟩, ⟨false, 5878716360464720⟩), (⟨false, 12002843199506236⟩, ⟨false, 5256397059892031⟩), (⟨false, 11286296787914862⟩, ⟨false, 4702272873599622⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨3009, 4096⟩, [⟨false, 8306248757341943⟩, ⟨false, 7062932261382679⟩, ⟨false, 6017999381118892⟩, ⟨false, 5138441381564781⟩, ⟨false, 4396910406679137⟩]⟩,
      some ⟨⟨3009, 4096⟩, ⟨1023, 1024⟩, [⟨false, 13695671391195339⟩, ⟨false, 13132192010243393⟩, ⟨false, 12605969363358262⟩, ⟨false, 12114028963605272⟩, ⟨false, 11653659452263988⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S01G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨327, 160⟩ ⟨35, 16⟩ ⟨55, 8⟩ ⟨347033421, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3835968156347967806⟩ ⟨22857, 50000⟩ ⟨1, 1⟩ supTailN20To24S01G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S01G0B0_bds supTailN20To24Sl00_a0_eq supTailN20To24Sl00_endN_eq supTailN20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨327, 160⟩ ⟨35, 16⟩ ⟨55, 8⟩ supTailN20To24S01G0B0.c ⟨⟨false, 3674937295934324736⟩, ⟨false, 3674937295934324736⟩⟩ ⟨⟨false, 12665496131713168158⟩, ⟨false, 12665496131713168158⟩⟩ ⟨⟨false, 137819835342694604⟩, ⟨false, 137819835342694604⟩⟩ ⟨⟨false, 398616923785189242⟩, ⟨false, 398616923785189242⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S01G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S01G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨327, 160⟩ ⟨35, 16⟩ ⟨55, 8⟩ supTailN20To24S01G0B0.c ⟨⟨false, 3674937295934324736⟩, ⟨false, 3674937295934324736⟩⟩ ⟨⟨false, 12665496131713168158⟩, ⟨false, 12665496131713168158⟩⟩ ⟨⟨false, 137819835342694604⟩, ⟨false, 137819835342694604⟩⟩ ⟨⟨false, 398616923785189242⟩, ⟨false, 398616923785189242⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S01G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S01G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨327, 160⟩ ⟨35, 16⟩ ⟨55, 8⟩ supTailN20To24S01G0B0.c ⟨⟨false, 3674937295934324736⟩, ⟨false, 3674937295934324736⟩⟩ ⟨⟨false, 12665496131713168158⟩, ⟨false, 12665496131713168158⟩⟩ ⟨⟨false, 137819835342694604⟩, ⟨false, 137819835342694604⟩⟩ ⟨⟨false, 398616923785189242⟩, ⟨false, 398616923785189242⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S01G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨327, 160⟩ ⟨35, 16⟩ ⟨55, 8⟩ supTailN20To24S01G0B0.c ⟨⟨false, 3674937295934324736⟩, ⟨false, 3674937295934324736⟩⟩ ⟨⟨false, 12665496131713168158⟩, ⟨false, 12665496131713168158⟩⟩ ⟨⟨false, 137819835342694604⟩, ⟨false, 137819835342694604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S01G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S01G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨327, 160⟩ ⟨35, 16⟩ ⟨55, 8⟩ supTailN20To24S01G0B0.c ⟨⟨false, 3674937295934324736⟩, ⟨false, 3674937295934324736⟩⟩ ⟨⟨false, 12665496131713168158⟩, ⟨false, 12665496131713168158⟩⟩ ⟨⟨false, 137819835342694604⟩, ⟨false, 137819835342694604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S01G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S01G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨327, 160⟩ ⟨35, 16⟩ ⟨55, 8⟩ supTailN20To24S01G0B0.c ⟨⟨false, 3674937295934324736⟩, ⟨false, 3674937295934324736⟩⟩ ⟨⟨false, 12665496131713168158⟩, ⟨false, 12665496131713168158⟩⟩ ⟨⟨false, 137819835342694604⟩, ⟨false, 137819835342694604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S01G0B0.highPanels))) = []))))))
    supTailN20To24S01G0B0_fin

private theorem supTailN20To24S01G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨327, 160⟩ ⟨35, 16⟩ ⟨55, 8⟩ ⟨347033421, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3835968156347967806⟩ supTailN20To24S01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S01G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S01G0B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S01G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN20To24Strip01_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip01 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN20To24Strip01_head supTailN20To24Strip01_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN20To24S01G0] at hgrp
  cases hgrp with
  | head => exact supTailN20To24S01G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN20To24Strip02_dbase :
    computeStripDBaseHi supTailN20To24Strip02.rhoLo supTailN20To24Strip02.rhoHi supTailN20To24Strip02.R
      supTailN20To24Strip02.bRhoHiHi supTailN20To24Strip02.bRhoLoHi supTailN20To24Strip02.sRhoLo = some ⟨false, 4005685623513336379⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip02_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip02 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S02G0_head :
    checkSupportHGroupHeader ⟨373, 160⟩ supTailN20To24S02G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S02G0B0_bds :
    computeSubcellBounds ⟨35, 16⟩ ⟨373, 160⟩ ⟨573, 80⟩ ⟨66704563, 100000000⟩ ⟨false, 4005685623513336379⟩
      ⟨8579, 20000⟩ ⟨1, 1⟩ supTailN20To24S02G0B0 =
      some (⟨⟨false, 3840669762221558989⟩, ⟨false, 3840669762221558989⟩⟩, ⟨⟨false, 14498434166175581210⟩, ⟨false, 14498434166175581210⟩⟩, ⟨⟨false, 159800579141237642⟩, ⟨false, 159800579141237642⟩⟩, ⟨⟨false, 429228988001231377⟩, ⟨false, 429228988001231377⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S02G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨35, 16⟩ ⟨373, 160⟩ ⟨573, 80⟩ supTailN20To24S02G0B0.c
      ⟨⟨false, 3840669762221558989⟩, ⟨false, 3840669762221558989⟩⟩ ⟨⟨false, 14498434166175581210⟩, ⟨false, 14498434166175581210⟩⟩ ⟨⟨false, 159800579141237642⟩, ⟨false, 159800579141237642⟩⟩ ⟨⟨false, 429228988001231377⟩, ⟨false, 429228988001231377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S02G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨677, 2560⟩, [(⟨false, 39895496852527844⟩, ⟨false, 152733844750142319⟩), (⟨false, 39824862704754689⟩, ⟨false, 149804978971911617⟩), (⟨false, 39701301969158397⟩, ⟨false, 147017978010585845⟩), (⟨false, 39533162965645713⟩, ⟨false, 144363325304619945⟩), (⟨false, 39327793023106042⟩, ⟨false, 141832256379556191⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S02G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨35, 16⟩ ⟨373, 160⟩ ⟨573, 80⟩ supTailN20To24S02G0B0.c
      ⟨⟨false, 3840669762221558989⟩, ⟨false, 3840669762221558989⟩⟩ ⟨⟨false, 14498434166175581210⟩, ⟨false, 14498434166175581210⟩⟩ ⟨⟨false, 159800579141237642⟩, ⟨false, 159800579141237642⟩⟩ ⟨⟨false, 429228988001231377⟩, ⟨false, 429228988001231377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S02G0B0.lowPanels =
      [some ⟨⟨677, 2560⟩, ⟨3, 10⟩, [(⟨false, 5552777744491690⟩, ⟨false, 1912523218352768⟩), (⟨false, 5164871779204796⟩, ⟨false, 1666366663516749⟩), (⟨false, 4796266114776592⟩, ⟨false, 1452065538667452⟩), (⟨false, 4448586519771506⟩, ⟨false, 1265476011100123⟩), (⟨false, 4123069179137438⟩, ⟨false, 1102995936761519⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S02G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨35, 16⟩ ⟨373, 160⟩ ⟨573, 80⟩ supTailN20To24S02G0B0.c
      ⟨⟨false, 3840669762221558989⟩, ⟨false, 3840669762221558989⟩⟩ ⟨⟨false, 14498434166175581210⟩, ⟨false, 14498434166175581210⟩⟩ ⟨⟨false, 159800579141237642⟩, ⟨false, 159800579141237642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S02G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨2997, 4096⟩, [⟨false, 11792348973746631⟩, ⟨false, 10162666814340570⟩, ⟨false, 8771544515729084⟩, ⟨false, 7582715010384574⟩, ⟨false, 6565580204719917⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S02G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨35, 16⟩ ⟨373, 160⟩ ⟨573, 80⟩ supTailN20To24S02G0B0.c
      ⟨⟨false, 3840669762221558989⟩, ⟨false, 3840669762221558989⟩⟩ ⟨⟨false, 14498434166175581210⟩, ⟨false, 14498434166175581210⟩⟩ ⟨⟨false, 159800579141237642⟩, ⟨false, 159800579141237642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S02G0B0.highPanels =
      [some ⟨⟨2997, 4096⟩, ⟨1023, 1024⟩, [⟨false, 15474430321504320⟩, ⟨false, 14880208188977539⟩, ⟨false, 14322561355746165⟩, ⟨false, 13798796960642068⟩, ⟨false, 13306440659170770⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S02G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨35, 16⟩ ⟨373, 160⟩ ⟨573, 80⟩ ⟨66704563, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨8579, 20000⟩ ⟨1, 1⟩ supTailN20To24S02G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨677, 2560⟩, [(⟨false, 39895496852527844⟩, ⟨false, 152733844750142319⟩), (⟨false, 39824862704754689⟩, ⟨false, 149804978971911617⟩), (⟨false, 39701301969158397⟩, ⟨false, 147017978010585845⟩), (⟨false, 39533162965645713⟩, ⟨false, 144363325304619945⟩), (⟨false, 39327793023106042⟩, ⟨false, 141832256379556191⟩)]⟩,
      some ⟨⟨677, 2560⟩, ⟨3, 10⟩, [(⟨false, 5552777744491690⟩, ⟨false, 1912523218352768⟩), (⟨false, 5164871779204796⟩, ⟨false, 1666366663516749⟩), (⟨false, 4796266114776592⟩, ⟨false, 1452065538667452⟩), (⟨false, 4448586519771506⟩, ⟨false, 1265476011100123⟩), (⟨false, 4123069179137438⟩, ⟨false, 1102995936761519⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨2997, 4096⟩, [⟨false, 11792348973746631⟩, ⟨false, 10162666814340570⟩, ⟨false, 8771544515729084⟩, ⟨false, 7582715010384574⟩, ⟨false, 6565580204719917⟩]⟩,
      some ⟨⟨2997, 4096⟩, ⟨1023, 1024⟩, [⟨false, 15474430321504320⟩, ⟨false, 14880208188977539⟩, ⟨false, 14322561355746165⟩, ⟨false, 13798796960642068⟩, ⟨false, 13306440659170770⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S02G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨35, 16⟩ ⟨373, 160⟩ ⟨573, 80⟩ ⟨66704563, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4005685623513336379⟩ ⟨8579, 20000⟩ ⟨1, 1⟩ supTailN20To24S02G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S02G0B0_bds supTailN20To24Sl00_a0_eq supTailN20To24Sl00_endN_eq supTailN20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨35, 16⟩ ⟨373, 160⟩ ⟨573, 80⟩ supTailN20To24S02G0B0.c ⟨⟨false, 3840669762221558989⟩, ⟨false, 3840669762221558989⟩⟩ ⟨⟨false, 14498434166175581210⟩, ⟨false, 14498434166175581210⟩⟩ ⟨⟨false, 159800579141237642⟩, ⟨false, 159800579141237642⟩⟩ ⟨⟨false, 429228988001231377⟩, ⟨false, 429228988001231377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S02G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S02G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨35, 16⟩ ⟨373, 160⟩ ⟨573, 80⟩ supTailN20To24S02G0B0.c ⟨⟨false, 3840669762221558989⟩, ⟨false, 3840669762221558989⟩⟩ ⟨⟨false, 14498434166175581210⟩, ⟨false, 14498434166175581210⟩⟩ ⟨⟨false, 159800579141237642⟩, ⟨false, 159800579141237642⟩⟩ ⟨⟨false, 429228988001231377⟩, ⟨false, 429228988001231377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S02G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S02G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨35, 16⟩ ⟨373, 160⟩ ⟨573, 80⟩ supTailN20To24S02G0B0.c ⟨⟨false, 3840669762221558989⟩, ⟨false, 3840669762221558989⟩⟩ ⟨⟨false, 14498434166175581210⟩, ⟨false, 14498434166175581210⟩⟩ ⟨⟨false, 159800579141237642⟩, ⟨false, 159800579141237642⟩⟩ ⟨⟨false, 429228988001231377⟩, ⟨false, 429228988001231377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S02G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨35, 16⟩ ⟨373, 160⟩ ⟨573, 80⟩ supTailN20To24S02G0B0.c ⟨⟨false, 3840669762221558989⟩, ⟨false, 3840669762221558989⟩⟩ ⟨⟨false, 14498434166175581210⟩, ⟨false, 14498434166175581210⟩⟩ ⟨⟨false, 159800579141237642⟩, ⟨false, 159800579141237642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S02G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S02G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨35, 16⟩ ⟨373, 160⟩ ⟨573, 80⟩ supTailN20To24S02G0B0.c ⟨⟨false, 3840669762221558989⟩, ⟨false, 3840669762221558989⟩⟩ ⟨⟨false, 14498434166175581210⟩, ⟨false, 14498434166175581210⟩⟩ ⟨⟨false, 159800579141237642⟩, ⟨false, 159800579141237642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S02G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S02G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨35, 16⟩ ⟨373, 160⟩ ⟨573, 80⟩ supTailN20To24S02G0B0.c ⟨⟨false, 3840669762221558989⟩, ⟨false, 3840669762221558989⟩⟩ ⟨⟨false, 14498434166175581210⟩, ⟨false, 14498434166175581210⟩⟩ ⟨⟨false, 159800579141237642⟩, ⟨false, 159800579141237642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S02G0B0.highPanels))) = []))))))
    supTailN20To24S02G0B0_fin

private theorem supTailN20To24S02G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨35, 16⟩ ⟨373, 160⟩ ⟨573, 80⟩ ⟨66704563, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4005685623513336379⟩ supTailN20To24S02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S02G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S02G0B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S02G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN20To24Strip02_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip02 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN20To24Strip02_head supTailN20To24Strip02_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN20To24S02G0] at hgrp
  cases hgrp with
  | head => exact supTailN20To24S02G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN20To24Strip03_dbase :
    computeStripDBaseHi supTailN20To24Strip03.rhoLo supTailN20To24Strip03.rhoHi supTailN20To24Strip03.R
      supTailN20To24Strip03.bRhoHiHi supTailN20To24Strip03.bRhoLoHi supTailN20To24Strip03.sRhoLo = some ⟨false, 4176694288496787395⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip03_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip03 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S03G0_head :
    checkSupportHGroupHeader ⟨99, 40⟩ supTailN20To24S03G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S03G0B0_bds :
    computeSubcellBounds ⟨373, 160⟩ ⟨99, 40⟩ ⟨149, 20⟩ ⟨641703621, 1000000000⟩ ⟨false, 4176694288496787395⟩
      ⟨10101, 25000⟩ ⟨1, 1⟩ supTailN20To24S03G0B0 =
      some (⟨⟨false, 4006402228508793242⟩, ⟨false, 4006402228508793242⟩⟩, ⟨⟨false, 16426403222307265562⟩, ⟨false, 16426403222307265562⟩⟩, ⟨⟨false, 182989186010310053⟩, ⟨false, 182989186010310053⟩⟩, ⟨⟨false, 459317066591030188⟩, ⟨false, 459317066591030188⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S03G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨373, 160⟩ ⟨99, 40⟩ ⟨149, 20⟩ supTailN20To24S03G0B0.c
      ⟨⟨false, 4006402228508793242⟩, ⟨false, 4006402228508793242⟩⟩ ⟨⟨false, 16426403222307265562⟩, ⟨false, 16426403222307265562⟩⟩ ⟨⟨false, 182989186010310053⟩, ⟨false, 182989186010310053⟩⟩ ⟨⟨false, 459317066591030188⟩, ⟨false, 459317066591030188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S03G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1493, 5120⟩, [(⟨false, 47022505243187187⟩, ⟨false, 159653591411615444⟩), (⟨false, 46804653870217959⟩, ⟨false, 156501172491194573⟩), (⟨false, 46536026273581452⟩, ⟨false, 153510807268297245⟩), (⟨false, 46227451821563554⟩, ⟨false, 150670786862315124⟩), (⟨false, 45889489149134136⟩, ⟨false, 147970403454207969⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S03G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨373, 160⟩ ⟨99, 40⟩ ⟨149, 20⟩ supTailN20To24S03G0B0.c
      ⟨⟨false, 4006402228508793242⟩, ⟨false, 4006402228508793242⟩⟩ ⟨⟨false, 16426403222307265562⟩, ⟨false, 16426403222307265562⟩⟩ ⟨⟨false, 182989186010310053⟩, ⟨false, 182989186010310053⟩⟩ ⟨⟨false, 459317066591030188⟩, ⟨false, 459317066591030188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S03G0B0.lowPanels =
      [some ⟨⟨1493, 5120⟩, ⟨31, 100⟩, [(⟨false, 3005988275621118⟩, ⟨false, 839531024288423⟩), (⟨false, 2788813534503841⟩, ⟨false, 725619681828580⟩), (⟨false, 2581905471907409⟩, ⟨false, 627194307987693⟩), (⟨false, 2385822176697252⟩, ⟨false, 542146103243771⟩), (⟨false, 2200846250743990⟩, ⟨false, 468653842661729⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S03G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨373, 160⟩ ⟨99, 40⟩ ⟨149, 20⟩ supTailN20To24S03G0B0.c
      ⟨⟨false, 4006402228508793242⟩, ⟨false, 4006402228508793242⟩⟩ ⟨⟨false, 16426403222307265562⟩, ⟨false, 16426403222307265562⟩⟩ ⟨⟨false, 182989186010310053⟩, ⟨false, 182989186010310053⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S03G0B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨1681, 2048⟩, [⟨false, 20842406744884487⟩, ⟨false, 18584792394884122⟩, ⟨false, 16611364580898022⟩, ⟨false, 14883513826600797⟩, ⟨false, 13368097035607555⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S03G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨373, 160⟩ ⟨99, 40⟩ ⟨149, 20⟩ supTailN20To24S03G0B0.c
      ⟨⟨false, 4006402228508793242⟩, ⟨false, 4006402228508793242⟩⟩ ⟨⟨false, 16426403222307265562⟩, ⟨false, 16426403222307265562⟩⟩ ⟨⟨false, 182989186010310053⟩, ⟨false, 182989186010310053⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S03G0B0.highPanels =
      [some ⟨⟨1681, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11566436368050853⟩, ⟨false, 11320806322223058⟩, ⟨false, 11084421313449259⟩, ⟨false, 10855634810084769⟩, ⟨false, 10634168190262170⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S03G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨373, 160⟩ ⟨99, 40⟩ ⟨149, 20⟩ ⟨641703621, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨10101, 25000⟩ ⟨1, 1⟩ supTailN20To24S03G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1493, 5120⟩, [(⟨false, 47022505243187187⟩, ⟨false, 159653591411615444⟩), (⟨false, 46804653870217959⟩, ⟨false, 156501172491194573⟩), (⟨false, 46536026273581452⟩, ⟨false, 153510807268297245⟩), (⟨false, 46227451821563554⟩, ⟨false, 150670786862315124⟩), (⟨false, 45889489149134136⟩, ⟨false, 147970403454207969⟩)]⟩,
      some ⟨⟨1493, 5120⟩, ⟨31, 100⟩, [(⟨false, 3005988275621118⟩, ⟨false, 839531024288423⟩), (⟨false, 2788813534503841⟩, ⟨false, 725619681828580⟩), (⟨false, 2581905471907409⟩, ⟨false, 627194307987693⟩), (⟨false, 2385822176697252⟩, ⟨false, 542146103243771⟩), (⟨false, 2200846250743990⟩, ⟨false, 468653842661729⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨1681, 2048⟩, [⟨false, 20842406744884487⟩, ⟨false, 18584792394884122⟩, ⟨false, 16611364580898022⟩, ⟨false, 14883513826600797⟩, ⟨false, 13368097035607555⟩]⟩,
      some ⟨⟨1681, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11566436368050853⟩, ⟨false, 11320806322223058⟩, ⟨false, 11084421313449259⟩, ⟨false, 10855634810084769⟩, ⟨false, 10634168190262170⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S03G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨373, 160⟩ ⟨99, 40⟩ ⟨149, 20⟩ ⟨641703621, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4176694288496787395⟩ ⟨10101, 25000⟩ ⟨1, 1⟩ supTailN20To24S03G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S03G0B0_bds supTailN20To24Sl00_a0_eq supTailN20To24Sl00_endN_eq supTailN20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨373, 160⟩ ⟨99, 40⟩ ⟨149, 20⟩ supTailN20To24S03G0B0.c ⟨⟨false, 4006402228508793242⟩, ⟨false, 4006402228508793242⟩⟩ ⟨⟨false, 16426403222307265562⟩, ⟨false, 16426403222307265562⟩⟩ ⟨⟨false, 182989186010310053⟩, ⟨false, 182989186010310053⟩⟩ ⟨⟨false, 459317066591030188⟩, ⟨false, 459317066591030188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S03G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S03G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨373, 160⟩ ⟨99, 40⟩ ⟨149, 20⟩ supTailN20To24S03G0B0.c ⟨⟨false, 4006402228508793242⟩, ⟨false, 4006402228508793242⟩⟩ ⟨⟨false, 16426403222307265562⟩, ⟨false, 16426403222307265562⟩⟩ ⟨⟨false, 182989186010310053⟩, ⟨false, 182989186010310053⟩⟩ ⟨⟨false, 459317066591030188⟩, ⟨false, 459317066591030188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S03G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S03G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨373, 160⟩ ⟨99, 40⟩ ⟨149, 20⟩ supTailN20To24S03G0B0.c ⟨⟨false, 4006402228508793242⟩, ⟨false, 4006402228508793242⟩⟩ ⟨⟨false, 16426403222307265562⟩, ⟨false, 16426403222307265562⟩⟩ ⟨⟨false, 182989186010310053⟩, ⟨false, 182989186010310053⟩⟩ ⟨⟨false, 459317066591030188⟩, ⟨false, 459317066591030188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S03G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨373, 160⟩ ⟨99, 40⟩ ⟨149, 20⟩ supTailN20To24S03G0B0.c ⟨⟨false, 4006402228508793242⟩, ⟨false, 4006402228508793242⟩⟩ ⟨⟨false, 16426403222307265562⟩, ⟨false, 16426403222307265562⟩⟩ ⟨⟨false, 182989186010310053⟩, ⟨false, 182989186010310053⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S03G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S03G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨373, 160⟩ ⟨99, 40⟩ ⟨149, 20⟩ supTailN20To24S03G0B0.c ⟨⟨false, 4006402228508793242⟩, ⟨false, 4006402228508793242⟩⟩ ⟨⟨false, 16426403222307265562⟩, ⟨false, 16426403222307265562⟩⟩ ⟨⟨false, 182989186010310053⟩, ⟨false, 182989186010310053⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S03G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S03G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨373, 160⟩ ⟨99, 40⟩ ⟨149, 20⟩ supTailN20To24S03G0B0.c ⟨⟨false, 4006402228508793242⟩, ⟨false, 4006402228508793242⟩⟩ ⟨⟨false, 16426403222307265562⟩, ⟨false, 16426403222307265562⟩⟩ ⟨⟨false, 182989186010310053⟩, ⟨false, 182989186010310053⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S03G0B0.highPanels))) = []))))))
    supTailN20To24S03G0B0_fin

private theorem supTailN20To24S03G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨373, 160⟩ ⟨99, 40⟩ ⟨149, 20⟩ ⟨641703621, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4176694288496787395⟩ supTailN20To24S03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S03G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S03G0B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S03G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN20To24Strip03_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip03 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN20To24Strip03_head supTailN20To24Strip03_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN20To24S03G0] at hgrp
  cases hgrp with
  | head => exact supTailN20To24S03G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN20To24Strip04_dbase :
    computeStripDBaseHi supTailN20To24Strip04.rhoLo supTailN20To24Strip04.rhoHi supTailN20To24Strip04.R
      supTailN20To24Strip04.bRhoHiHi supTailN20To24Strip04.bRhoLoHi supTailN20To24Strip04.sRhoLo = some ⟨false, 4578597964780175517⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip04_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip04 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S04G0_head :
    checkSupportHGroupHeader ⟨221, 80⟩ supTailN20To24S04G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S04G0B0_bds :
    computeSubcellBounds ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩ ⟨false, 4578597964780175517⟩
      ⟨36199, 100000⟩ ⟨136199, 200000⟩ supTailN20To24S04G0B0 =
      some (⟨⟨false, 3970079436506154529⟩, ⟨false, 3970079436506154529⟩⟩, ⟨⟨false, 19084156878227465183⟩, ⟨false, 19084156878227465183⟩⟩, ⟨⟨false, 233040417877067319⟩, ⟨false, 233040417877067319⟩⟩, ⟨⟨false, 518340919871310965⟩, ⟨false, 518340919871310965⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G0B0.c
      ⟨⟨false, 3970079436506154529⟩, ⟨false, 3970079436506154529⟩⟩ ⟨⟨false, 19084156878227465183⟩, ⟨false, 19084156878227465183⟩⟩ ⟨⟨false, 233040417877067319⟩, ⟨false, 233040417877067319⟩⟩ ⟨⟨false, 518340919871310965⟩, ⟨false, 518340919871310965⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S04G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨29, 100⟩, [(⟨false, 60410668081793106⟩, ⟨false, 159719211890336834⟩), (⟨false, 60469522374331773⟩, ⟨false, 156584159203133963⟩), (⟨false, 60470546924333898⟩, ⟨false, 153609511719450201⟩), (⟨false, 60421472357317159⟩, ⟨false, 150783761571254223⟩), (⟨false, 60327739857846597⟩, ⟨false, 148096378530719114⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G0B0.c
      ⟨⟨false, 3970079436506154529⟩, ⟨false, 3970079436506154529⟩⟩ ⟨⟨false, 19084156878227465183⟩, ⟨false, 19084156878227465183⟩⟩ ⟨⟨false, 233040417877067319⟩, ⟨false, 233040417877067319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S04G0B0.highPanels =
      [some ⟨⟨29, 100⟩, ⟨1687, 2048⟩, [⟨false, 23940326744843583⟩, ⟨false, 21378186609369273⟩, ⟨false, 19128813076832101⟩, ⟨false, 17150876258852930⟩, ⟨false, 15408792609091510⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G0B0.c
      ⟨⟨false, 3970079436506154529⟩, ⟨false, 3970079436506154529⟩⟩ ⟨⟨false, 19084156878227465183⟩, ⟨false, 19084156878227465183⟩⟩ ⟨⟨false, 233040417877067319⟩, ⟨false, 233040417877067319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S04G0B0.highPanels =
      [some ⟨⟨1687, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10638943186570961⟩, ⟨false, 10390221044304437⟩, ⟨false, 10150179798365723⟩, ⟨false, 9918318958151135⟩, ⟨false, 9694318734672724⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨36199, 100000⟩ ⟨136199, 200000⟩ supTailN20To24S04G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨29, 100⟩, [(⟨false, 60410668081793106⟩, ⟨false, 159719211890336834⟩), (⟨false, 60469522374331773⟩, ⟨false, 156584159203133963⟩), (⟨false, 60470546924333898⟩, ⟨false, 153609511719450201⟩), (⟨false, 60421472357317159⟩, ⟨false, 150783761571254223⟩), (⟨false, 60327739857846597⟩, ⟨false, 148096378530719114⟩)]⟩]
      [some ⟨⟨29, 100⟩, ⟨1687, 2048⟩, [⟨false, 23940326744843583⟩, ⟨false, 21378186609369273⟩, ⟨false, 19128813076832101⟩, ⟨false, 17150876258852930⟩, ⟨false, 15408792609091510⟩]⟩,
      some ⟨⟨1687, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10638943186570961⟩, ⟨false, 10390221044304437⟩, ⟨false, 10150179798365723⟩, ⟨false, 9918318958151135⟩, ⟨false, 9694318734672724⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S04G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4578597964780175517⟩ ⟨36199, 100000⟩ ⟨136199, 200000⟩ supTailN20To24S04G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S04G0B0_bds supTailN20To24Sl00_a0_eq supTailN20To24Sl00_endN_eq supTailN20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G0B0.c ⟨⟨false, 3970079436506154529⟩, ⟨false, 3970079436506154529⟩⟩ ⟨⟨false, 19084156878227465183⟩, ⟨false, 19084156878227465183⟩⟩ ⟨⟨false, 233040417877067319⟩, ⟨false, 233040417877067319⟩⟩ ⟨⟨false, 518340919871310965⟩, ⟨false, 518340919871310965⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S04G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S04G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G0B0.c ⟨⟨false, 3970079436506154529⟩, ⟨false, 3970079436506154529⟩⟩ ⟨⟨false, 19084156878227465183⟩, ⟨false, 19084156878227465183⟩⟩ ⟨⟨false, 233040417877067319⟩, ⟨false, 233040417877067319⟩⟩ ⟨⟨false, 518340919871310965⟩, ⟨false, 518340919871310965⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN20To24S04G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G0B0.c ⟨⟨false, 3970079436506154529⟩, ⟨false, 3970079436506154529⟩⟩ ⟨⟨false, 19084156878227465183⟩, ⟨false, 19084156878227465183⟩⟩ ⟨⟨false, 233040417877067319⟩, ⟨false, 233040417877067319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S04G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S04G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G0B0.c ⟨⟨false, 3970079436506154529⟩, ⟨false, 3970079436506154529⟩⟩ ⟨⟨false, 19084156878227465183⟩, ⟨false, 19084156878227465183⟩⟩ ⟨⟨false, 233040417877067319⟩, ⟨false, 233040417877067319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S04G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S04G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G0B0.c ⟨⟨false, 3970079436506154529⟩, ⟨false, 3970079436506154529⟩⟩ ⟨⟨false, 19084156878227465183⟩, ⟨false, 19084156878227465183⟩⟩ ⟨⟨false, 233040417877067319⟩, ⟨false, 233040417877067319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S04G0B0.highPanels))) = []))))))
    supTailN20To24S04G0B0_fin

private theorem supTailN20To24S04G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4578597964780175517⟩ supTailN20To24S04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S04G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S04G0B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S04G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN20To24S04G1_head :
    checkSupportHGroupHeader ⟨221, 80⟩ supTailN20To24S04G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S04G1B0_bds :
    computeSubcellBounds ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩ ⟨false, 4578597964780175517⟩
      ⟨136199, 200000⟩ ⟨336199, 400000⟩ supTailN20To24S04G1B0 =
      some (⟨⟨false, 4132535881362774860⟩, ⟨false, 4132535881362774860⟩⟩, ⟨⟨false, 20334482307448587583⟩, ⟨false, 20334482307448587583⟩⟩, ⟨⟨false, 229548338819020645⟩, ⟨false, 229548338819020645⟩⟩, ⟨⟨false, 514442626705085143⟩, ⟨false, 514442626705085143⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G1B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G1B0.c
      ⟨⟨false, 4132535881362774860⟩, ⟨false, 4132535881362774860⟩⟩ ⟨⟨false, 20334482307448587583⟩, ⟨false, 20334482307448587583⟩⟩ ⟨⟨false, 229548338819020645⟩, ⟨false, 229548338819020645⟩⟩ ⟨⟨false, 514442626705085143⟩, ⟨false, 514442626705085143⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S04G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6523, 25600⟩, [(⟨false, 42409755859565757⟩, ⟨false, 161556665278182071⟩), (⟨false, 42671594449939778⟩, ⟨false, 158746116518747685⟩), (⟨false, 42861892121739779⟩, ⟨false, 156052931091619035⟩), (⟨false, 42988268166161450⟩, ⟨false, 153470521915022344⟩), (⟨false, 43057768444989511⟩, ⟨false, 150992728326411175⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G1B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G1B0.c
      ⟨⟨false, 4132535881362774860⟩, ⟨false, 4132535881362774860⟩⟩ ⟨⟨false, 20334482307448587583⟩, ⟨false, 20334482307448587583⟩⟩ ⟨⟨false, 229548338819020645⟩, ⟨false, 229548338819020645⟩⟩ ⟨⟨false, 514442626705085143⟩, ⟨false, 514442626705085143⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S04G1B0.lowPanels =
      [some ⟨⟨6523, 25600⟩, ⟨31, 100⟩, [(⟨false, 13044640756911605⟩, ⟨false, 4632991387350175⟩), (⟨false, 12424085428316846⟩, ⟨false, 4132176928934099⟩), (⟨false, 11810886600860585⟩, ⟨false, 3686359691631152⟩), (⟨false, 11209565361262897⟩, ⟨false, 3289412244857870⟩), (⟨false, 10623622072664363⟩, ⟨false, 2935898635723334⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G1B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G1B0.c
      ⟨⟨false, 4132535881362774860⟩, ⟨false, 4132535881362774860⟩⟩ ⟨⟨false, 20334482307448587583⟩, ⟨false, 20334482307448587583⟩⟩ ⟨⟨false, 229548338819020645⟩, ⟨false, 229548338819020645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S04G1B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨1687, 2048⟩, [⟨false, 24765446452090638⟩, ⟨false, 22131382346112690⟩, ⟨false, 19808134560688189⟩, ⟨false, 17756570255247332⟩, ⟨false, 15942696372366263⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G1B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G1B0.c
      ⟨⟨false, 4132535881362774860⟩, ⟨false, 4132535881362774860⟩⟩ ⟨⟨false, 20334482307448587583⟩, ⟨false, 20334482307448587583⟩⟩ ⟨⟨false, 229548338819020645⟩, ⟨false, 229548338819020645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S04G1B0.highPanels =
      [some ⟨⟨1687, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10899008401229202⟩, ⟨false, 10650993181126622⟩, ⟨false, 10411820245856494⟩, ⟨false, 10181581105097245⟩, ⟨false, 9958732069462749⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G1B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨136199, 200000⟩ ⟨336199, 400000⟩ supTailN20To24S04G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6523, 25600⟩, [(⟨false, 42409755859565757⟩, ⟨false, 161556665278182071⟩), (⟨false, 42671594449939778⟩, ⟨false, 158746116518747685⟩), (⟨false, 42861892121739779⟩, ⟨false, 156052931091619035⟩), (⟨false, 42988268166161450⟩, ⟨false, 153470521915022344⟩), (⟨false, 43057768444989511⟩, ⟨false, 150992728326411175⟩)]⟩,
      some ⟨⟨6523, 25600⟩, ⟨31, 100⟩, [(⟨false, 13044640756911605⟩, ⟨false, 4632991387350175⟩), (⟨false, 12424085428316846⟩, ⟨false, 4132176928934099⟩), (⟨false, 11810886600860585⟩, ⟨false, 3686359691631152⟩), (⟨false, 11209565361262897⟩, ⟨false, 3289412244857870⟩), (⟨false, 10623622072664363⟩, ⟨false, 2935898635723334⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨1687, 2048⟩, [⟨false, 24765446452090638⟩, ⟨false, 22131382346112690⟩, ⟨false, 19808134560688189⟩, ⟨false, 17756570255247332⟩, ⟨false, 15942696372366263⟩]⟩,
      some ⟨⟨1687, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10899008401229202⟩, ⟨false, 10650993181126622⟩, ⟨false, 10411820245856494⟩, ⟨false, 10181581105097245⟩, ⟨false, 9958732069462749⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S04G1B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4578597964780175517⟩ ⟨136199, 200000⟩ ⟨336199, 400000⟩ supTailN20To24S04G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S04G1B0_bds supTailN20To24Sl00_a0_eq supTailN20To24Sl00_endN_eq supTailN20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G1B0.c ⟨⟨false, 4132535881362774860⟩, ⟨false, 4132535881362774860⟩⟩ ⟨⟨false, 20334482307448587583⟩, ⟨false, 20334482307448587583⟩⟩ ⟨⟨false, 229548338819020645⟩, ⟨false, 229548338819020645⟩⟩ ⟨⟨false, 514442626705085143⟩, ⟨false, 514442626705085143⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S04G1B0.lowPanels)) (congrArg₂ List.append supTailN20To24S04G1B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G1B0.c ⟨⟨false, 4132535881362774860⟩, ⟨false, 4132535881362774860⟩⟩ ⟨⟨false, 20334482307448587583⟩, ⟨false, 20334482307448587583⟩⟩ ⟨⟨false, 229548338819020645⟩, ⟨false, 229548338819020645⟩⟩ ⟨⟨false, 514442626705085143⟩, ⟨false, 514442626705085143⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S04G1B0.lowPanels)) (congrArg₂ List.append supTailN20To24S04G1B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G1B0.c ⟨⟨false, 4132535881362774860⟩, ⟨false, 4132535881362774860⟩⟩ ⟨⟨false, 20334482307448587583⟩, ⟨false, 20334482307448587583⟩⟩ ⟨⟨false, 229548338819020645⟩, ⟨false, 229548338819020645⟩⟩ ⟨⟨false, 514442626705085143⟩, ⟨false, 514442626705085143⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S04G1B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G1B0.c ⟨⟨false, 4132535881362774860⟩, ⟨false, 4132535881362774860⟩⟩ ⟨⟨false, 20334482307448587583⟩, ⟨false, 20334482307448587583⟩⟩ ⟨⟨false, 229548338819020645⟩, ⟨false, 229548338819020645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S04G1B0.highPanels)) (congrArg₂ List.append supTailN20To24S04G1B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G1B0.c ⟨⟨false, 4132535881362774860⟩, ⟨false, 4132535881362774860⟩⟩ ⟨⟨false, 20334482307448587583⟩, ⟨false, 20334482307448587583⟩⟩ ⟨⟨false, 229548338819020645⟩, ⟨false, 229548338819020645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S04G1B0.highPanels)) (congrArg₂ List.append supTailN20To24S04G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G1B0.c ⟨⟨false, 4132535881362774860⟩, ⟨false, 4132535881362774860⟩⟩ ⟨⟨false, 20334482307448587583⟩, ⟨false, 20334482307448587583⟩⟩ ⟨⟨false, 229548338819020645⟩, ⟨false, 229548338819020645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S04G1B0.highPanels))) = []))))))
    supTailN20To24S04G1B0_fin

private theorem supTailN20To24S04G1_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4578597964780175517⟩ supTailN20To24S04G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S04G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S04G1B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S04G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN20To24S04G2_head :
    checkSupportHGroupHeader ⟨221, 80⟩ supTailN20To24S04G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S04G2B0_bds :
    computeSubcellBounds ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩ ⟨false, 4578597964780175517⟩
      ⟨336199, 400000⟩ ⟨736199, 800000⟩ supTailN20To24S04G2B0 =
      some (⟨⟨false, 4132902695194623336⟩, ⟨false, 4132902695194623336⟩⟩, ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩, ⟨⟨false, 221776307367129890⟩, ⟨false, 221776307367129890⟩⟩, ⟨⟨false, 505658653615125977⟩, ⟨false, 505658653615125977⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G2B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G2B0.c
      ⟨⟨false, 4132902695194623336⟩, ⟨false, 4132902695194623336⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 221776307367129890⟩, ⟨false, 221776307367129890⟩⟩ ⟨⟨false, 505658653615125977⟩, ⟨false, 505658653615125977⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S04G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3497, 12800⟩, [(⟨false, 46894270969928206⟩, ⟨false, 163638668917293447⟩), (⟨false, 46984714390676327⟩, ⟨false, 160628243946718107⟩), (⟨false, 47000553275918153⟩, ⟨false, 157754812786921975⟩), (⟨false, 46951074169966131⟩, ⟨false, 155009840822790770⟩), (⟨false, 46844608081825651⟩, ⟨false, 152385413431043856⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G2B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G2B0.c
      ⟨⟨false, 4132902695194623336⟩, ⟨false, 4132902695194623336⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 221776307367129890⟩, ⟨false, 221776307367129890⟩⟩ ⟨⟨false, 505658653615125977⟩, ⟨false, 505658653615125977⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S04G2B0.lowPanels =
      [some ⟨⟨3497, 12800⟩, ⟨31, 100⟩, [(⟨false, 8329571094054952⟩, ⟨false, 2581558176563865⟩), (⟨false, 7896367353897409⟩, ⟨false, 2281950101594398⟩), (⟨false, 7471394106378817⟩, ⟨false, 2017556881197145⟩), (⟨false, 7057280197928618⟩, ⟨false, 1784199991189001⟩), (⟨false, 6656029199304558⟩, ⟨false, 1578200066700328⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G2B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G2B0.c
      ⟨⟨false, 4132902695194623336⟩, ⟨false, 4132902695194623336⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 221776307367129890⟩, ⟨false, 221776307367129890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S04G2B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨1687, 2048⟩, [⟨false, 24779969681858929⟩, ⟨false, 22145046444585140⟩, ⟨false, 19820983401037356⟩, ⟨false, 17768648411547528⟩, ⟨false, 15954048228378147⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G2B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G2B0.c
      ⟨⟨false, 4132902695194623336⟩, ⟨false, 4132902695194623336⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 221776307367129890⟩, ⟨false, 221776307367129890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S04G2B0.highPanels =
      [some ⟨⟨1687, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10905619518845161⟩, ⟨false, 10657746547238515⟩, ⟨false, 10418679615957936⟩, ⟨false, 10188559557688871⟩, ⟨false, 9965819773039397⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G2B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨336199, 400000⟩ ⟨736199, 800000⟩ supTailN20To24S04G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨3497, 12800⟩, [(⟨false, 46894270969928206⟩, ⟨false, 163638668917293447⟩), (⟨false, 46984714390676327⟩, ⟨false, 160628243946718107⟩), (⟨false, 47000553275918153⟩, ⟨false, 157754812786921975⟩), (⟨false, 46951074169966131⟩, ⟨false, 155009840822790770⟩), (⟨false, 46844608081825651⟩, ⟨false, 152385413431043856⟩)]⟩,
      some ⟨⟨3497, 12800⟩, ⟨31, 100⟩, [(⟨false, 8329571094054952⟩, ⟨false, 2581558176563865⟩), (⟨false, 7896367353897409⟩, ⟨false, 2281950101594398⟩), (⟨false, 7471394106378817⟩, ⟨false, 2017556881197145⟩), (⟨false, 7057280197928618⟩, ⟨false, 1784199991189001⟩), (⟨false, 6656029199304558⟩, ⟨false, 1578200066700328⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨1687, 2048⟩, [⟨false, 24779969681858929⟩, ⟨false, 22145046444585140⟩, ⟨false, 19820983401037356⟩, ⟨false, 17768648411547528⟩, ⟨false, 15954048228378147⟩]⟩,
      some ⟨⟨1687, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10905619518845161⟩, ⟨false, 10657746547238515⟩, ⟨false, 10418679615957936⟩, ⟨false, 10188559557688871⟩, ⟨false, 9965819773039397⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S04G2B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4578597964780175517⟩ ⟨336199, 400000⟩ ⟨736199, 800000⟩ supTailN20To24S04G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S04G2B0_bds supTailN20To24Sl00_a0_eq supTailN20To24Sl00_endN_eq supTailN20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G2B0.c ⟨⟨false, 4132902695194623336⟩, ⟨false, 4132902695194623336⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 221776307367129890⟩, ⟨false, 221776307367129890⟩⟩ ⟨⟨false, 505658653615125977⟩, ⟨false, 505658653615125977⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S04G2B0.lowPanels)) (congrArg₂ List.append supTailN20To24S04G2B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G2B0.c ⟨⟨false, 4132902695194623336⟩, ⟨false, 4132902695194623336⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 221776307367129890⟩, ⟨false, 221776307367129890⟩⟩ ⟨⟨false, 505658653615125977⟩, ⟨false, 505658653615125977⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S04G2B0.lowPanels)) (congrArg₂ List.append supTailN20To24S04G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G2B0.c ⟨⟨false, 4132902695194623336⟩, ⟨false, 4132902695194623336⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 221776307367129890⟩, ⟨false, 221776307367129890⟩⟩ ⟨⟨false, 505658653615125977⟩, ⟨false, 505658653615125977⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S04G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G2B0.c ⟨⟨false, 4132902695194623336⟩, ⟨false, 4132902695194623336⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 221776307367129890⟩, ⟨false, 221776307367129890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S04G2B0.highPanels)) (congrArg₂ List.append supTailN20To24S04G2B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G2B0.c ⟨⟨false, 4132902695194623336⟩, ⟨false, 4132902695194623336⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 221776307367129890⟩, ⟨false, 221776307367129890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S04G2B0.highPanels)) (congrArg₂ List.append supTailN20To24S04G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G2B0.c ⟨⟨false, 4132902695194623336⟩, ⟨false, 4132902695194623336⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 221776307367129890⟩, ⟨false, 221776307367129890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S04G2B0.highPanels))) = []))))))
    supTailN20To24S04G2B0_fin

private theorem supTailN20To24S04G2_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4578597964780175517⟩ supTailN20To24S04G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S04G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S04G2B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S04G2B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN20To24S04G3_head :
    checkSupportHGroupHeader ⟨221, 80⟩ supTailN20To24S04G3 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S04G3B0_bds :
    computeSubcellBounds ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩ ⟨false, 4578597964780175517⟩
      ⟨736199, 800000⟩ ⟨1, 1⟩ supTailN20To24S04G3B0 =
      some (⟨⟨false, 4176318303124771955⟩, ⟨false, 4176318303124771955⟩⟩, ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩, ⟨⟨false, 217279218083482846⟩, ⟨false, 217279218083482846⟩⟩, ⟨⟨false, 500505627373567377⟩, ⟨false, 500505627373567377⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G3B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G3B0.c
      ⟨⟨false, 4176318303124771955⟩, ⟨false, 4176318303124771955⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 217279218083482846⟩, ⟨false, 217279218083482846⟩⟩ ⟨⟨false, 500505627373567377⟩, ⟨false, 500505627373567377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S04G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5581, 25600⟩, [(⟨false, 31016905355874037⟩, ⟨false, 155102775907360902⟩), (⟨false, 31478625949143105⟩, ⟨false, 152793540634016109⟩), (⟨false, 31885040220270910⟩, ⟨false, 150561719968087069⟩), (⟨false, 32240370739751914⟩, ⟨false, 148403939956330205⟩), (⟨false, 32548560792851965⟩, ⟨false, 146316993395344373⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G3B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G3B0.c
      ⟨⟨false, 4176318303124771955⟩, ⟨false, 4176318303124771955⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 217279218083482846⟩, ⟨false, 217279218083482846⟩⟩ ⟨⟨false, 500505627373567377⟩, ⟨false, 500505627373567377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S04G3B0.lowPanels =
      [some ⟨⟨5581, 25600⟩, ⟨31, 100⟩, [(⟨false, 22292232017251206⟩, ⟨false, 11015482783548140⟩), (⟨false, 21445013410081884⟩, ⟨false, 10010009475119240⟩), (⟨false, 20593710344562225⟩, ⟨false, 9099721528078659⟩), (⟨false, 19746225232586806⟩, ⟨false, 8275275409857746⟩), (⟨false, 18909693932568347⟩, ⟨false, 7528277179346757⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G3B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G3B0.c
      ⟨⟨false, 4176318303124771955⟩, ⟨false, 4176318303124771955⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 217279218083482846⟩, ⟨false, 217279218083482846⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S04G3B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨2997, 4096⟩, [⟨false, 20065312170830313⟩, ⟨false, 17717594473998471⟩, ⟨false, 15660081712471255⟩, ⟨false, 13855606852195381⟩, ⟨false, 12271890288506812⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G3B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G3B0.c
      ⟨⟨false, 4176318303124771955⟩, ⟨false, 4176318303124771955⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 217279218083482846⟩, ⟨false, 217279218083482846⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S04G3B0.highPanels =
      [some ⟨⟨2997, 4096⟩, ⟨1023, 1024⟩, [⟨false, 17756292934063859⟩, ⟨false, 17134125645042692⟩, ⟨false, 16545172423990494⟩, ⟨false, 15989301426822535⟩, ⟨false, 15463241061386062⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S04G3B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨736199, 800000⟩ ⟨1, 1⟩ supTailN20To24S04G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5581, 25600⟩, [(⟨false, 31016905355874037⟩, ⟨false, 155102775907360902⟩), (⟨false, 31478625949143105⟩, ⟨false, 152793540634016109⟩), (⟨false, 31885040220270910⟩, ⟨false, 150561719968087069⟩), (⟨false, 32240370739751914⟩, ⟨false, 148403939956330205⟩), (⟨false, 32548560792851965⟩, ⟨false, 146316993395344373⟩)]⟩,
      some ⟨⟨5581, 25600⟩, ⟨31, 100⟩, [(⟨false, 22292232017251206⟩, ⟨false, 11015482783548140⟩), (⟨false, 21445013410081884⟩, ⟨false, 10010009475119240⟩), (⟨false, 20593710344562225⟩, ⟨false, 9099721528078659⟩), (⟨false, 19746225232586806⟩, ⟨false, 8275275409857746⟩), (⟨false, 18909693932568347⟩, ⟨false, 7528277179346757⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨2997, 4096⟩, [⟨false, 20065312170830313⟩, ⟨false, 17717594473998471⟩, ⟨false, 15660081712471255⟩, ⟨false, 13855606852195381⟩, ⟨false, 12271890288506812⟩]⟩,
      some ⟨⟨2997, 4096⟩, ⟨1023, 1024⟩, [⟨false, 17756292934063859⟩, ⟨false, 17134125645042692⟩, ⟨false, 16545172423990494⟩, ⟨false, 15989301426822535⟩, ⟨false, 15463241061386062⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S04G3B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4578597964780175517⟩ ⟨736199, 800000⟩ ⟨1, 1⟩ supTailN20To24S04G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S04G3B0_bds supTailN20To24Sl00_a0_eq supTailN20To24Sl00_endN_eq supTailN20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G3B0.c ⟨⟨false, 4176318303124771955⟩, ⟨false, 4176318303124771955⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 217279218083482846⟩, ⟨false, 217279218083482846⟩⟩ ⟨⟨false, 500505627373567377⟩, ⟨false, 500505627373567377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S04G3B0.lowPanels)) (congrArg₂ List.append supTailN20To24S04G3B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G3B0.c ⟨⟨false, 4176318303124771955⟩, ⟨false, 4176318303124771955⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 217279218083482846⟩, ⟨false, 217279218083482846⟩⟩ ⟨⟨false, 500505627373567377⟩, ⟨false, 500505627373567377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S04G3B0.lowPanels)) (congrArg₂ List.append supTailN20To24S04G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G3B0.c ⟨⟨false, 4176318303124771955⟩, ⟨false, 4176318303124771955⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 217279218083482846⟩, ⟨false, 217279218083482846⟩⟩ ⟨⟨false, 500505627373567377⟩, ⟨false, 500505627373567377⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S04G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G3B0.c ⟨⟨false, 4176318303124771955⟩, ⟨false, 4176318303124771955⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 217279218083482846⟩, ⟨false, 217279218083482846⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S04G3B0.highPanels)) (congrArg₂ List.append supTailN20To24S04G3B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G3B0.c ⟨⟨false, 4176318303124771955⟩, ⟨false, 4176318303124771955⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 217279218083482846⟩, ⟨false, 217279218083482846⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S04G3B0.highPanels)) (congrArg₂ List.append supTailN20To24S04G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ supTailN20To24S04G3B0.c ⟨⟨false, 4176318303124771955⟩, ⟨false, 4176318303124771955⟩⟩ ⟨⟨false, 20567541702245699360⟩, ⟨false, 20567541702245699360⟩⟩ ⟨⟨false, 217279218083482846⟩, ⟨false, 217279218083482846⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S04G3B0.highPanels))) = []))))))
    supTailN20To24S04G3B0_fin

private theorem supTailN20To24S04G3_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨99, 40⟩ ⟨221, 80⟩ ⟨321, 40⟩ ⟨297789331, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4578597964780175517⟩ supTailN20To24S04G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S04G3_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S04G3B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S04G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN20To24Strip04_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip04 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN20To24Strip04_head supTailN20To24Strip04_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN20To24S04G0, supTailN20To24S04G1, supTailN20To24S04G2, supTailN20To24S04G3] at hgrp
  cases hgrp with
  | head => exact supTailN20To24S04G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN20To24S04G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN20To24S04G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supTailN20To24S04G3_ok
        | tail _ hgrp =>
          nomatch hgrp

end BerryEsseen
