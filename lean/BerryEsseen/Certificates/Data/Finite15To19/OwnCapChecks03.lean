module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.Finite15To19.OwnCapData

@[expose] public section

namespace BerryEsseen.Data.Finite15To19

private theorem supOwnCap15To19_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnCap15To19_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnCap15To19_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24_dbase :
    computeStripDBaseHi supOwnB0_24Strip.rhoLo supOwnB0_24Strip.rhoHi supOwnB0_24Strip.R
      supOwnB0_24Strip.bRhoHiHi supOwnB0_24Strip.bRhoLoHi supOwnB0_24Strip.sRhoLo = some ⟨false, 2336723616262512270⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_24Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_24G0_head :
    checkSupportHGroupHeader ⟨26, 25⟩ supOwnB0_24G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_24B0_bds :
    computeSubcellBounds ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ ⟨61674041, 62500000⟩ ⟨false, 2336723616262512270⟩ ⟨96153, 100000⟩ ⟨1, 1⟩ supOwnB0_24B0 =
      some (⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩, ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩, ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩, ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_24B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 47529894980260⟩, ⟨false, 26917599947680929⟩), (⟨false, 50607713149345⟩, ⟨false, 26889798459318678⟩), (⟨false, 53674391087081⟩, ⟨false, 26862046359025857⟩), (⟨false, 56729966163942⟩, ⟨false, 26834343543533881⟩), (⟨false, 59774475626780⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_24B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3510631585786246⟩, ⟨false, 70716239943062666⟩), (⟨false, 3593823495585837⟩, ⟨false, 69007814704266279⟩), (⟨false, 3666183541889418⟩, ⟨false, 67365022860180456⟩), (⟨false, 3728644775965655⟩, ⟨false, 65784715968327254⟩), (⟨false, 3782083475430202⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_24B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2927056851945484⟩, ⟨false, 10746230700165314⟩), (⟨false, 2779407338400757⟩, ⟨false, 9653025967854169⟩), (⟨false, 2630646756750252⟩, ⟨false, 8675789566739682⟩), (⟨false, 2482871730172727⟩, ⟨false, 7801699150515526⟩), (⟨false, 2337694804086278⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_24B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1394296928508715⟩, ⟨false, 2264417837898393⟩), (⟨false, 1196446717181063⟩, ⟨false, 1847892292696522⟩), (⟨false, 1023943616160567⟩, ⟨false, 1509432522651866⟩), (⟨false, 874354511388785⟩, ⟨false, 1234120945007936⟩), (⟨false, 745212489542972⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_24B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 332763803400217⟩, ⟨false, 295123826533061⟩), (⟨false, 249412836772605⟩, ⟨false, 212083474774441⟩), (⟨false, 186585719697140⟩, ⟨false, 152623644229015⟩), (⟨false, 139372534427470⟩, ⟨false, 109983676500877⟩), (⟨false, 103979100575737⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_24B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8576632362803⟩, ⟨false, 4864526980044⟩, ⟨false, 2767977500077⟩, ⟨false, 1579585118056⟩, ⟨false, 903781443866⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_24B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 487344822⟩, ⟨false, 151787938⟩, ⟨false, 47501756⟩, ⟨false, 14929174⟩, ⟨false, 4710214⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_24B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 17605918361⟩, ⟨false, 8002463421⟩, ⟨false, 3738129109⟩, ⟨false, 1788200286⟩, ⟨false, 872589973⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c
      ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_24B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8518280631718503⟩, ⟨false, 8033353993860466⟩, ⟨false, 7604685108639896⟩, ⟨false, 7222318546693783⟩, ⟨false, 6879090294510634⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_24B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ ⟨61674041, 62500000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨96153, 100000⟩ ⟨1, 1⟩ supOwnB0_24B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 47529894980260⟩, ⟨false, 26917599947680929⟩), (⟨false, 50607713149345⟩, ⟨false, 26889798459318678⟩), (⟨false, 53674391087081⟩, ⟨false, 26862046359025857⟩), (⟨false, 56729966163942⟩, ⟨false, 26834343543533881⟩), (⟨false, 59774475626780⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3510631585786246⟩, ⟨false, 70716239943062666⟩), (⟨false, 3593823495585837⟩, ⟨false, 69007814704266279⟩), (⟨false, 3666183541889418⟩, ⟨false, 67365022860180456⟩), (⟨false, 3728644775965655⟩, ⟨false, 65784715968327254⟩), (⟨false, 3782083475430202⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2927056851945484⟩, ⟨false, 10746230700165314⟩), (⟨false, 2779407338400757⟩, ⟨false, 9653025967854169⟩), (⟨false, 2630646756750252⟩, ⟨false, 8675789566739682⟩), (⟨false, 2482871730172727⟩, ⟨false, 7801699150515526⟩), (⟨false, 2337694804086278⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1394296928508715⟩, ⟨false, 2264417837898393⟩), (⟨false, 1196446717181063⟩, ⟨false, 1847892292696522⟩), (⟨false, 1023943616160567⟩, ⟨false, 1509432522651866⟩), (⟨false, 874354511388785⟩, ⟨false, 1234120945007936⟩), (⟨false, 745212489542972⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 332763803400217⟩, ⟨false, 295123826533061⟩), (⟨false, 249412836772605⟩, ⟨false, 212083474774441⟩), (⟨false, 186585719697140⟩, ⟨false, 152623644229015⟩), (⟨false, 139372534427470⟩, ⟨false, 109983676500877⟩), (⟨false, 103979100575737⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8576632362803⟩, ⟨false, 4864526980044⟩, ⟨false, 2767977500077⟩, ⟨false, 1579585118056⟩, ⟨false, 903781443866⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 487344822⟩, ⟨false, 151787938⟩, ⟨false, 47501756⟩, ⟨false, 14929174⟩, ⟨false, 4710214⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 17605918361⟩, ⟨false, 8002463421⟩, ⟨false, 3738129109⟩, ⟨false, 1788200286⟩, ⟨false, 872589973⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8518280631718503⟩, ⟨false, 8033353993860466⟩, ⟨false, 7604685108639896⟩, ⟨false, 7222318546693783⟩, ⟨false, 6879090294510634⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_24B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ ⟨61674041, 62500000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2336723616262512270⟩ ⟨96153, 100000⟩ ⟨1, 1⟩ supOwnB0_24B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_24B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_24B0.lowPanels) (congrArg₂ List.append supOwnB0_24B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_24B0.lowPanels) (congrArg₂ List.append supOwnB0_24B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_24B0.lowPanels) (congrArg₂ List.append supOwnB0_24B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_24B0.lowPanels) (congrArg₂ List.append supOwnB0_24B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_24B0.lowPanels) (congrArg₂ List.append supOwnB0_24B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 63106011214103820⟩, ⟨false, 63106011214103820⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_24B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_24B0.highPanels) (congrArg₂ List.append supOwnB0_24B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_24B0.highPanels) (congrArg₂ List.append supOwnB0_24B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_24B0.highPanels) (congrArg₂ List.append supOwnB0_24B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_24B0.highPanels) (congrArg₂ List.append supOwnB0_24B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ supOwnB0_24B0.c ⟨⟨false, 2336723616262512270⟩, ⟨false, 2336723616262512270⟩⟩ ⟨⟨false, 1363741436877813286⟩, ⟨false, 1363741436877813286⟩⟩ ⟨⟨false, 3454154194749458⟩, ⟨false, 3454154194749458⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_24B0.highPanels)) = [])))))))))
    supOwnB0_24B0_fin

private theorem supOwnB0_24G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨831, 800⟩ ⟨26, 25⟩ ⟨3, 1⟩ ⟨61674041, 62500000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2336723616262512270⟩ supOwnB0_24G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_24G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_24B0] at hsc
  cases hsc with
  | head => exact supOwnB0_24B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_24Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_24Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_24_head supOwnB0_24_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_24G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_24G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_25_dbase :
    computeStripDBaseHi supOwnB0_25Strip.rhoLo supOwnB0_25Strip.rhoHi supOwnB0_25Strip.R
      supOwnB0_25Strip.bRhoHiHi supOwnB0_25Strip.bRhoLoHi supOwnB0_25Strip.sRhoLo = some ⟨false, 2337692998428193229⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_25_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_25Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_25G0_head :
    checkSupportHGroupHeader ⟨833, 800⟩ supOwnB0_25G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_25B0_bds :
    computeSubcellBounds ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ ⟨986375461, 1000000000⟩ ⟨false, 2337692998428193229⟩ ⟨48019, 50000⟩ ⟨1, 1⟩ supOwnB0_25B0 =
      some (⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩, ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩, ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩, ⟨⟨false, 64095538387513346⟩, ⟨false, 64095538387513346⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_25B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c
      ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 64095538387513346⟩, ⟨false, 64095538387513346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_25B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 48268876026526⟩, ⟨false, 26917599947680929⟩), (⟨false, 51394549089656⟩, ⟨false, 26889798459318678⟩), (⟨false, 54508908946745⟩, ⟨false, 26862046359025857⟩), (⟨false, 57611993548749⟩, ⟨false, 26834343543533881⟩), (⟨false, 60703840721061⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_25B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c
      ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 64095538387513346⟩, ⟨false, 64095538387513346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_25B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3557217540137161⟩, ⟨false, 70716239943062666⟩), (⟨false, 3641590042701103⟩, ⟨false, 69007814704266279⟩), (⟨false, 3714989830424654⟩, ⟨false, 67365022860180456⟩), (⟨false, 3778362011870301⟩, ⟨false, 65784715968327254⟩), (⟨false, 3832593618546577⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_25B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c
      ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 64095538387513346⟩, ⟨false, 64095538387513346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_25B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2957700966293566⟩, ⟨false, 10746230700165314⟩), (⟨false, 2808550087595581⟩, ⟨false, 9653025967854169⟩), (⟨false, 2658271488209430⟩, ⟨false, 8675789566739682⟩), (⟨false, 2508983810067046⟩, ⟨false, 7801699150515526⟩), (⟨false, 2362316669141009⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_25B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c
      ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 64095538387513346⟩, ⟨false, 64095538387513346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_25B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1406534391522199⟩, ⟨false, 2264417837898393⟩), (⟨false, 1206955534052225⟩, ⟨false, 1847892292696522⟩), (⟨false, 1032942818758132⟩, ⟨false, 1509432522651866⟩), (⟨false, 882042795904232⟩, ⟨false, 1234120945007936⟩), (⟨false, 751767681074358⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_25B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c
      ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 64095538387513346⟩, ⟨false, 64095538387513346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_25B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 335640169450847⟩, ⟨false, 295123826533061⟩), (⟨false, 251588426071790⟩, ⟨false, 212083474774441⟩), (⟨false, 188227536739490⟩, ⟨false, 152623644229015⟩), (⟨false, 140609227716482⟩, ⟨false, 109983676500877⟩), (⟨false, 104909202514764⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_25B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c
      ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_25B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8639493488326⟩, ⟨false, 4901948509434⟩, ⟨false, 2790279579215⟩, ⟨false, 1592889225046⟩, ⟨false, 911724487116⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_25B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c
      ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_25B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 515837046⟩, ⟨false, 161074949⟩, ⟨false, 50540417⟩, ⟨false, 15926569⟩, ⟨false, 5038469⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_25B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c
      ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_25B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 18345764722⟩, ⟨false, 8333317931⟩, ⟨false, 3890731717⟩, ⟨false, 1860792901⟩, ⟨false, 908137194⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_25B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c
      ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_25B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8571837933642137⟩, ⟨false, 8085053630567838⟩, ⟨false, 7654798588946014⟩, ⟨false, 7271017549651125⟩, ⟨false, 6926514825049479⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_25B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ ⟨986375461, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨48019, 50000⟩ ⟨1, 1⟩ supOwnB0_25B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 48268876026526⟩, ⟨false, 26917599947680929⟩), (⟨false, 51394549089656⟩, ⟨false, 26889798459318678⟩), (⟨false, 54508908946745⟩, ⟨false, 26862046359025857⟩), (⟨false, 57611993548749⟩, ⟨false, 26834343543533881⟩), (⟨false, 60703840721061⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3557217540137161⟩, ⟨false, 70716239943062666⟩), (⟨false, 3641590042701103⟩, ⟨false, 69007814704266279⟩), (⟨false, 3714989830424654⟩, ⟨false, 67365022860180456⟩), (⟨false, 3778362011870301⟩, ⟨false, 65784715968327254⟩), (⟨false, 3832593618546577⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2957700966293566⟩, ⟨false, 10746230700165314⟩), (⟨false, 2808550087595581⟩, ⟨false, 9653025967854169⟩), (⟨false, 2658271488209430⟩, ⟨false, 8675789566739682⟩), (⟨false, 2508983810067046⟩, ⟨false, 7801699150515526⟩), (⟨false, 2362316669141009⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1406534391522199⟩, ⟨false, 2264417837898393⟩), (⟨false, 1206955534052225⟩, ⟨false, 1847892292696522⟩), (⟨false, 1032942818758132⟩, ⟨false, 1509432522651866⟩), (⟨false, 882042795904232⟩, ⟨false, 1234120945007936⟩), (⟨false, 751767681074358⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 335640169450847⟩, ⟨false, 295123826533061⟩), (⟨false, 251588426071790⟩, ⟨false, 212083474774441⟩), (⟨false, 188227536739490⟩, ⟨false, 152623644229015⟩), (⟨false, 140609227716482⟩, ⟨false, 109983676500877⟩), (⟨false, 104909202514764⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8639493488326⟩, ⟨false, 4901948509434⟩, ⟨false, 2790279579215⟩, ⟨false, 1592889225046⟩, ⟨false, 911724487116⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 515837046⟩, ⟨false, 161074949⟩, ⟨false, 50540417⟩, ⟨false, 15926569⟩, ⟨false, 5038469⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 18345764722⟩, ⟨false, 8333317931⟩, ⟨false, 3890731717⟩, ⟨false, 1860792901⟩, ⟨false, 908137194⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8571837933642137⟩, ⟨false, 8085053630567838⟩, ⟨false, 7654798588946014⟩, ⟨false, 7271017549651125⟩, ⟨false, 6926514825049479⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_25B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ ⟨986375461, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2337692998428193229⟩ ⟨48019, 50000⟩ ⟨1, 1⟩ supOwnB0_25B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_25B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 64095538387513346⟩, ⟨false, 64095538387513346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_25B0.lowPanels) (congrArg₂ List.append supOwnB0_25B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 64095538387513346⟩, ⟨false, 64095538387513346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_25B0.lowPanels) (congrArg₂ List.append supOwnB0_25B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 64095538387513346⟩, ⟨false, 64095538387513346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_25B0.lowPanels) (congrArg₂ List.append supOwnB0_25B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 64095538387513346⟩, ⟨false, 64095538387513346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_25B0.lowPanels) (congrArg₂ List.append supOwnB0_25B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 64095538387513346⟩, ⟨false, 64095538387513346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_25B0.lowPanels) (congrArg₂ List.append supOwnB0_25B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 64095538387513346⟩, ⟨false, 64095538387513346⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_25B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_25B0.highPanels) (congrArg₂ List.append supOwnB0_25B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_25B0.highPanels) (congrArg₂ List.append supOwnB0_25B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_25B0.highPanels) (congrArg₂ List.append supOwnB0_25B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_25B0.highPanels) (congrArg₂ List.append supOwnB0_25B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ supOwnB0_25B0.c ⟨⟨false, 2337692998428193229⟩, ⟨false, 2337692998428193229⟩⟩ ⟨⟨false, 1370329559761280979⟩, ⟨false, 1370329559761280979⟩⟩ ⟨⟨false, 3563328487472467⟩, ⟨false, 3563328487472467⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_25B0.highPanels)) = [])))))))))
    supOwnB0_25B0_fin

private theorem supOwnB0_25G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨26, 25⟩ ⟨833, 800⟩ ⟨3, 1⟩ ⟨986375461, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2337692998428193229⟩ supOwnB0_25G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_25G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_25B0] at hsc
  cases hsc with
  | head => exact supOwnB0_25B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_25Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_25Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_25_head supOwnB0_25_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_25G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_25G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_26_dbase :
    computeStripDBaseHi supOwnB0_26Strip.rhoLo supOwnB0_26Strip.rhoHi supOwnB0_26Strip.R
      supOwnB0_26Strip.bRhoHiHi supOwnB0_26Strip.bRhoLoHi supOwnB0_26Strip.sRhoLo = some ⟨false, 2338662643459977239⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_26_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_26Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_26G0_head :
    checkSupportHGroupHeader ⟨417, 400⟩ supOwnB0_26G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_26B0_bds :
    computeSubcellBounds ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ ⟨492983247, 500000000⟩ ⟨false, 2338662643459977239⟩ ⟨95923, 100000⟩ ⟨1, 1⟩ supOwnB0_26B0 =
      some (⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩, ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩, ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩, ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_26B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_26B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 48997209089316⟩, ⟨false, 26917599947680929⟩), (⟨false, 52170047479745⟩, ⟨false, 26889798459318678⟩), (⟨false, 55331402178714⟩, ⟨false, 26862046359025857⟩), (⟨false, 58481311709291⟩, ⟨false, 26834343543533881⟩), (⟨false, 61619814467114⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_26B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_26B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3603230626122812⟩, ⟨false, 70716239943062666⟩), (⟨false, 3688768274834789⟩, ⟨false, 69007814704266279⟩), (⟨false, 3763194040158204⟩, ⟨false, 67365022860180456⟩), (⟨false, 3827464957041153⟩, ⟨false, 65784715968327254⟩), (⟨false, 3882478685806880⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_26B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_26B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2988013971002969⟩, ⟨false, 10746230700165314⟩), (⟨false, 2837379079849386⟩, ⟨false, 9653025967854169⟩), (⟨false, 2685599843740115⟩, ⟨false, 8675789566739682⟩), (⟨false, 2534816691462877⟩, ⟨false, 7801699150515526⟩), (⟨false, 2386676133542963⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_26B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_26B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1418674088915514⟩, ⟨false, 2264417837898393⟩), (⟨false, 1217379911277707⟩, ⟨false, 1847892292696522⟩), (⟨false, 1041869275310729⟩, ⟨false, 1509432522651866⟩), (⟨false, 889668541700265⟩, ⟨false, 1234120945007936⟩), (⟨false, 758269205556540⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_26B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_26B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 338507151968648⟩, ⟨false, 295123826533061⟩), (⟨false, 253757247939956⟩, ⟨false, 212083474774441⟩), (⟨false, 189864486485426⟩, ⟨false, 152623644229015⟩), (⟨false, 141842429009069⟩, ⟨false, 109983676500877⟩), (⟨false, 105836804909221⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_26B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_26B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8702817933622⟩, ⟨false, 4939658331733⟩, ⟨false, 2812761003040⟩, ⟨false, 1606304863259⟩, ⟨false, 919736859639⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_26B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_26B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 545959369⟩, ⟨false, 170912759⟩, ⟨false, 53766121⟩, ⟨false, 16987739⟩, ⟨false, 5388537⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_26B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_26B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 19107211121⟩, ⟨false, 8685662936⟩, ⟨false, 4057032102⟩, ⟨false, 1940956667⟩, ⟨false, 947604454⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_26B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c
      ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_26B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8625639440650566⟩, ⟨false, 8137021094927817⟩, ⟨false, 7705127537926255⟩, ⟨false, 7319923509044945⟩, ⟨false, 6974140356063356⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_26B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ ⟨492983247, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨95923, 100000⟩ ⟨1, 1⟩ supOwnB0_26B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 48997209089316⟩, ⟨false, 26917599947680929⟩), (⟨false, 52170047479745⟩, ⟨false, 26889798459318678⟩), (⟨false, 55331402178714⟩, ⟨false, 26862046359025857⟩), (⟨false, 58481311709291⟩, ⟨false, 26834343543533881⟩), (⟨false, 61619814467114⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3603230626122812⟩, ⟨false, 70716239943062666⟩), (⟨false, 3688768274834789⟩, ⟨false, 69007814704266279⟩), (⟨false, 3763194040158204⟩, ⟨false, 67365022860180456⟩), (⟨false, 3827464957041153⟩, ⟨false, 65784715968327254⟩), (⟨false, 3882478685806880⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2988013971002969⟩, ⟨false, 10746230700165314⟩), (⟨false, 2837379079849386⟩, ⟨false, 9653025967854169⟩), (⟨false, 2685599843740115⟩, ⟨false, 8675789566739682⟩), (⟨false, 2534816691462877⟩, ⟨false, 7801699150515526⟩), (⟨false, 2386676133542963⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1418674088915514⟩, ⟨false, 2264417837898393⟩), (⟨false, 1217379911277707⟩, ⟨false, 1847892292696522⟩), (⟨false, 1041869275310729⟩, ⟨false, 1509432522651866⟩), (⟨false, 889668541700265⟩, ⟨false, 1234120945007936⟩), (⟨false, 758269205556540⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 338507151968648⟩, ⟨false, 295123826533061⟩), (⟨false, 253757247939956⟩, ⟨false, 212083474774441⟩), (⟨false, 189864486485426⟩, ⟨false, 152623644229015⟩), (⟨false, 141842429009069⟩, ⟨false, 109983676500877⟩), (⟨false, 105836804909221⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8702817933622⟩, ⟨false, 4939658331733⟩, ⟨false, 2812761003040⟩, ⟨false, 1606304863259⟩, ⟨false, 919736859639⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 545959369⟩, ⟨false, 170912759⟩, ⟨false, 53766121⟩, ⟨false, 16987739⟩, ⟨false, 5388537⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 19107211121⟩, ⟨false, 8685662936⟩, ⟨false, 4057032102⟩, ⟨false, 1940956667⟩, ⟨false, 947604454⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8625639440650566⟩, ⟨false, 8137021094927817⟩, ⟨false, 7705127537926255⟩, ⟨false, 7319923509044945⟩, ⟨false, 6974140356063356⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_26B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ ⟨492983247, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2338662643459977239⟩ ⟨95923, 100000⟩ ⟨1, 1⟩ supOwnB0_26B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_26B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_26B0.lowPanels) (congrArg₂ List.append supOwnB0_26B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_26B0.lowPanels) (congrArg₂ List.append supOwnB0_26B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_26B0.lowPanels) (congrArg₂ List.append supOwnB0_26B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_26B0.lowPanels) (congrArg₂ List.append supOwnB0_26B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_26B0.lowPanels) (congrArg₂ List.append supOwnB0_26B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 65070683490880140⟩, ⟨false, 65070683490880140⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_26B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_26B0.highPanels) (congrArg₂ List.append supOwnB0_26B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_26B0.highPanels) (congrArg₂ List.append supOwnB0_26B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_26B0.highPanels) (congrArg₂ List.append supOwnB0_26B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_26B0.highPanels) (congrArg₂ List.append supOwnB0_26B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ supOwnB0_26B0.c ⟨⟨false, 2338662643459977239⟩, ⟨false, 2338662643459977239⟩⟩ ⟨⟨false, 1376917682644748678⟩, ⟨false, 1376917682644748678⟩⟩ ⟨⟨false, 3672577736690050⟩, ⟨false, 3672577736690050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_26B0.highPanels)) = [])))))))))
    supOwnB0_26B0_fin

private theorem supOwnB0_26G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨833, 800⟩ ⟨417, 400⟩ ⟨3, 1⟩ ⟨492983247, 500000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2338662643459977239⟩ supOwnB0_26G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_26G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_26B0] at hsc
  cases hsc with
  | head => exact supOwnB0_26B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_26Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_26Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_26_head supOwnB0_26_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_26G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_26G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_27_dbase :
    computeStripDBaseHi supOwnB0_27Strip.rhoLo supOwnB0_27Strip.rhoHi supOwnB0_27Strip.R
      supOwnB0_27Strip.bRhoHiHi supOwnB0_27Strip.bRhoLoHi supOwnB0_27Strip.sRhoLo = some ⟨false, 2340602724427697420⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_27_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_27Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_27G0_head :
    checkSupportHGroupHeader ⟨209, 200⟩ supOwnB0_27G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_27B0_bds :
    computeSubcellBounds ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ ⟨492574623, 500000000⟩ ⟨false, 2340602724427697420⟩ ⟨95693, 100000⟩ ⟨1, 1⟩ supOwnB0_27B0 =
      some (⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩, ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩, ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩, ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_27B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_27B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 49474431369613⟩, ⟨false, 26922934901385721⟩), (⟨false, 52679376312358⟩, ⟨false, 26895479030130051⟩), (⟨false, 55872870531888⟩, ⟨false, 26868071313314288⟩), (⟨false, 59054951950345⟩, ⟨false, 26840711651531366⟩), (⟨false, 62225658366031⟩, ⟨false, 26813399945595234⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_27B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_27B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3647791500635838⟩, ⟨false, 71051494892337873⟩), (⟨false, 3736226237177287⟩, ⟨false, 69351699169401412⟩), (⟨false, 3813443207542111⟩, ⟨false, 67716493202414355⟩), (⟨false, 3880393604108333⟩, ⟨false, 66142864298708651⟩), (⟨false, 3937977833844847⟩, ⟨false, 64627820488045721⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_27B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_27B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3049423980131681⟩, ⟨false, 10970213446367635⟩), (⟨false, 2899825578686649⟩, ⟨false, 9866675145805611⟩), (⟨false, 2748576230999110⟩, ⟨false, 8878905893198772⟩), (⟨false, 2597872174249784⟩, ⟨false, 7994246461656374⟩), (⟨false, 2449414780651045⟩, ⟨false, 7201477076150988⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_27B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_27B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1468941781590391⟩, ⟨false, 2354656356083646⟩), (⟨false, 1263850935885162⟩, ⟨false, 1926163293723454⟩), (⟨false, 1084476010962817⟩, ⟨false, 1577128279802553⟩), (⟨false, 928456364383884⟩, ⟨false, 1292527219318846⟩), (⟨false, 793365138170300⟩, ⟨false, 1060233301936757⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_27B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_27B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 360278752813866⟩, ⟨false, 314472891415776⟩), (⟨false, 271291490072161⟩, ⟨false, 226880612878071⟩), (⟨false, 203885856929147⟩, ⟨false, 163912709000205⟩), (⟨false, 152987335766115⟩, ⟨false, 118579255003646⟩), (⟨false, 114649939089049⟩, ⟨false, 85894530905780⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_27B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_27B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 10063054971256⟩, ⟨false, 5760039835708⟩, ⟨false, 3307613912185⟩, ⟨false, 1904840907433⟩, ⟨false, 1099863511343⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_27B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_27B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 810285718⟩, ⟨false, 259874516⟩, ⟨false, 83744483⟩, ⟨false, 27101531⟩, ⟨false, 8804335⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_27B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_27B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 15473640675⟩, ⟨false, 6931062708⟩, ⟨false, 3192755711⟩, ⟨false, 1507402048⟩, ⟨false, 726626586⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_27B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c
      ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_27B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8032967976064228⟩, ⟨false, 7559546657608462⟩, ⟨false, 7141148662379395⟩, ⟨false, 6768353560167669⟩, ⟨false, 6434062398990877⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_27B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ ⟨492574623, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨95693, 100000⟩ ⟨1, 1⟩ supOwnB0_27B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 49474431369613⟩, ⟨false, 26922934901385721⟩), (⟨false, 52679376312358⟩, ⟨false, 26895479030130051⟩), (⟨false, 55872870531888⟩, ⟨false, 26868071313314288⟩), (⟨false, 59054951950345⟩, ⟨false, 26840711651531366⟩), (⟨false, 62225658366031⟩, ⟨false, 26813399945595234⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3647791500635838⟩, ⟨false, 71051494892337873⟩), (⟨false, 3736226237177287⟩, ⟨false, 69351699169401412⟩), (⟨false, 3813443207542111⟩, ⟨false, 67716493202414355⟩), (⟨false, 3880393604108333⟩, ⟨false, 66142864298708651⟩), (⟨false, 3937977833844847⟩, ⟨false, 64627820488045721⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3049423980131681⟩, ⟨false, 10970213446367635⟩), (⟨false, 2899825578686649⟩, ⟨false, 9866675145805611⟩), (⟨false, 2748576230999110⟩, ⟨false, 8878905893198772⟩), (⟨false, 2597872174249784⟩, ⟨false, 7994246461656374⟩), (⟨false, 2449414780651045⟩, ⟨false, 7201477076150988⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1468941781590391⟩, ⟨false, 2354656356083646⟩), (⟨false, 1263850935885162⟩, ⟨false, 1926163293723454⟩), (⟨false, 1084476010962817⟩, ⟨false, 1577128279802553⟩), (⟨false, 928456364383884⟩, ⟨false, 1292527219318846⟩), (⟨false, 793365138170300⟩, ⟨false, 1060233301936757⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 360278752813866⟩, ⟨false, 314472891415776⟩), (⟨false, 271291490072161⟩, ⟨false, 226880612878071⟩), (⟨false, 203885856929147⟩, ⟨false, 163912709000205⟩), (⟨false, 152987335766115⟩, ⟨false, 118579255003646⟩), (⟨false, 114649939089049⟩, ⟨false, 85894530905780⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 10063054971256⟩, ⟨false, 5760039835708⟩, ⟨false, 3307613912185⟩, ⟨false, 1904840907433⟩, ⟨false, 1099863511343⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 810285718⟩, ⟨false, 259874516⟩, ⟨false, 83744483⟩, ⟨false, 27101531⟩, ⟨false, 8804335⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 15473640675⟩, ⟨false, 6931062708⟩, ⟨false, 3192755711⟩, ⟨false, 1507402048⟩, ⟨false, 726626586⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8032967976064228⟩, ⟨false, 7559546657608462⟩, ⟨false, 7141148662379395⟩, ⟨false, 6768353560167669⟩, ⟨false, 6434062398990877⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_27B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ ⟨492574623, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2340602724427697420⟩ ⟨95693, 100000⟩ ⟨1, 1⟩ supOwnB0_27B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_27B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_27B0.lowPanels) (congrArg₂ List.append supOwnB0_27B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_27B0.lowPanels) (congrArg₂ List.append supOwnB0_27B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_27B0.lowPanels) (congrArg₂ List.append supOwnB0_27B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_27B0.lowPanels) (congrArg₂ List.append supOwnB0_27B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_27B0.lowPanels) (congrArg₂ List.append supOwnB0_27B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 66980330407684802⟩, ⟨false, 66980330407684802⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_27B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_27B0.highPanels) (congrArg₂ List.append supOwnB0_27B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_27B0.highPanels) (congrArg₂ List.append supOwnB0_27B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_27B0.highPanels) (congrArg₂ List.append supOwnB0_27B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_27B0.highPanels) (congrArg₂ List.append supOwnB0_27B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ supOwnB0_27B0.c ⟨⟨false, 2340602724427697420⟩, ⟨false, 2340602724427697420⟩⟩ ⟨⟨false, 1390093928411684070⟩, ⟨false, 1390093928411684070⟩⟩ ⟨⟨false, 3891301050068020⟩, ⟨false, 3891301050068020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_27B0.highPanels)) = [])))))))))
    supOwnB0_27B0_fin

private theorem supOwnB0_27G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨417, 400⟩ ⟨209, 200⟩ ⟨3, 1⟩ ⟨492574623, 500000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2340602724427697420⟩ supOwnB0_27G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_27G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_27B0] at hsc
  cases hsc with
  | head => exact supOwnB0_27B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_27Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_27Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_27_head supOwnB0_27_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_27G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_27G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_28_dbase :
    computeStripDBaseHi supOwnB0_28Strip.rhoLo supOwnB0_28Strip.rhoHi supOwnB0_28Strip.R
      supOwnB0_28Strip.bRhoHiHi supOwnB0_28Strip.bRhoLoHi supOwnB0_28Strip.sRhoLo = some ⟨false, 2342543855706908298⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_28_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_28Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_28G0_head :
    checkSupportHGroupHeader ⟨419, 400⟩ supOwnB0_28G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_28B0_bds :
    computeSubcellBounds ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ ⟨984332909, 1000000000⟩ ⟨false, 2342543855706908298⟩ ⟨19093, 20000⟩ ⟨1, 1⟩ supOwnB0_28B0 =
      some (⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩, ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩, ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩, ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_28B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_28B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 51813399805682⟩, ⟨false, 26917599947680929⟩), (⟨false, 55168608412193⟩, ⟨false, 26889798459318678⟩), (⟨false, 58511674073679⟩, ⟨false, 26862046359025857⟩), (⟨false, 61842637525529⟩, ⟨false, 26834343543533881⟩), (⟨false, 65161539368369⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_28B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_28B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3782566033214572⟩, ⟨false, 70716239943062666⟩), (⟨false, 3872628851948477⟩, ⟨false, 69007814704266279⟩), (⟨false, 3951036790362904⟩, ⟨false, 67365022860180456⟩), (⟨false, 4018793425381007⟩, ⟨false, 65784715968327254⟩), (⟨false, 4076838041640126⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_28B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_28B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3107095231637294⟩, ⟨false, 10746230700165314⟩), (⟨false, 2950635052943012⟩, ⟨false, 9653025967854169⟩), (⟨false, 2792964216472507⟩, ⟨false, 8675789566739682⟩), (⟨false, 2636308833921020⟩, ⟨false, 7801699150515526⟩), (⟨false, 2482381892896899⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_28B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_28B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1466303808835232⟩, ⟨false, 2264417837898393⟩), (⟨false, 1258274999215683⟩, ⟨false, 1847892292696522⟩), (⟨false, 1076883807761403⟩, ⟨false, 1509432522651866⟩), (⟨false, 919577228651091⟩, ⟨false, 1234120945007936⟩), (⟨false, 783765308932025⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_28B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_28B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 349887276370000⟩, ⟨false, 295123826533061⟩), (⟨false, 262369390814134⟩, ⟨false, 212083474774441⟩), (⟨false, 196367009898369⟩, ⟨false, 152623644229015⟩), (⟨false, 146742859074184⟩, ⟨false, 109983676500877⟩), (⟨false, 109524123364653⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_28B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_28B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8960820477230⟩, ⟨false, 5093426696411⟩, ⟨false, 2904509888733⟩, ⟨false, 1661101890023⟩, ⟨false, 952491979152⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_28B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_28B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 684840577⟩, ⟨false, 216491169⟩, ⟨false, 68788323⟩, ⟨false, 21956873⟩, ⟨false, 7037324⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_28B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_28B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 22536398889⟩, ⟨false, 10239041270⟩, ⟨false, 4779753973⟩, ⟨false, 2286488438⟩, ⟨false, 1117195097⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_28B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c
      ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_28B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8843403652998856⟩, ⟨false, 8347348228019081⟩, ⟨false, 7908667006638723⟩, ⟨false, 7517668760479729⟩, ⟨false, 7166690686818052⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_28B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ ⟨984332909, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨19093, 20000⟩ ⟨1, 1⟩ supOwnB0_28B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 51813399805682⟩, ⟨false, 26917599947680929⟩), (⟨false, 55168608412193⟩, ⟨false, 26889798459318678⟩), (⟨false, 58511674073679⟩, ⟨false, 26862046359025857⟩), (⟨false, 61842637525529⟩, ⟨false, 26834343543533881⟩), (⟨false, 65161539368369⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3782566033214572⟩, ⟨false, 70716239943062666⟩), (⟨false, 3872628851948477⟩, ⟨false, 69007814704266279⟩), (⟨false, 3951036790362904⟩, ⟨false, 67365022860180456⟩), (⟨false, 4018793425381007⟩, ⟨false, 65784715968327254⟩), (⟨false, 4076838041640126⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3107095231637294⟩, ⟨false, 10746230700165314⟩), (⟨false, 2950635052943012⟩, ⟨false, 9653025967854169⟩), (⟨false, 2792964216472507⟩, ⟨false, 8675789566739682⟩), (⟨false, 2636308833921020⟩, ⟨false, 7801699150515526⟩), (⟨false, 2482381892896899⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1466303808835232⟩, ⟨false, 2264417837898393⟩), (⟨false, 1258274999215683⟩, ⟨false, 1847892292696522⟩), (⟨false, 1076883807761403⟩, ⟨false, 1509432522651866⟩), (⟨false, 919577228651091⟩, ⟨false, 1234120945007936⟩), (⟨false, 783765308932025⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 349887276370000⟩, ⟨false, 295123826533061⟩), (⟨false, 262369390814134⟩, ⟨false, 212083474774441⟩), (⟨false, 196367009898369⟩, ⟨false, 152623644229015⟩), (⟨false, 146742859074184⟩, ⟨false, 109983676500877⟩), (⟨false, 109524123364653⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8960820477230⟩, ⟨false, 5093426696411⟩, ⟨false, 2904509888733⟩, ⟨false, 1661101890023⟩, ⟨false, 952491979152⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 684840577⟩, ⟨false, 216491169⟩, ⟨false, 68788323⟩, ⟨false, 21956873⟩, ⟨false, 7037324⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 22536398889⟩, ⟨false, 10239041270⟩, ⟨false, 4779753973⟩, ⟨false, 2286488438⟩, ⟨false, 1117195097⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8843403652998856⟩, ⟨false, 8347348228019081⟩, ⟨false, 7908667006638723⟩, ⟨false, 7517668760479729⟩, ⟨false, 7166690686818052⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_28B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ ⟨984332909, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2342543855706908298⟩ ⟨19093, 20000⟩ ⟨1, 1⟩ supOwnB0_28B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_28B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_28B0.lowPanels) (congrArg₂ List.append supOwnB0_28B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_28B0.lowPanels) (congrArg₂ List.append supOwnB0_28B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_28B0.lowPanels) (congrArg₂ List.append supOwnB0_28B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_28B0.lowPanels) (congrArg₂ List.append supOwnB0_28B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_28B0.lowPanels) (congrArg₂ List.append supOwnB0_28B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 68839534204988416⟩, ⟨false, 68839534204988416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_28B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_28B0.highPanels) (congrArg₂ List.append supOwnB0_28B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_28B0.highPanels) (congrArg₂ List.append supOwnB0_28B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_28B0.highPanels) (congrArg₂ List.append supOwnB0_28B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_28B0.highPanels) (congrArg₂ List.append supOwnB0_28B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ supOwnB0_28B0.c ⟨⟨false, 2342543855706908298⟩, ⟨false, 2342543855706908298⟩⟩ ⟨⟨false, 1403270174178619466⟩, ⟨false, 1403270174178619466⟩⟩ ⟨⟨false, 4110324467558402⟩, ⟨false, 4110324467558402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_28B0.highPanels)) = [])))))))))
    supOwnB0_28B0_fin

private theorem supOwnB0_28G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨209, 200⟩ ⟨419, 400⟩ ⟨3, 1⟩ ⟨984332909, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2342543855706908298⟩ supOwnB0_28G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_28G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_28B0] at hsc
  cases hsc with
  | head => exact supOwnB0_28B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_28Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_28Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_28_head supOwnB0_28_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_28G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_28G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_29_dbase :
    computeStripDBaseHi supOwnB0_29Strip.rhoLo supOwnB0_29Strip.rhoHi supOwnB0_29Strip.R
      supOwnB0_29Strip.bRhoHiHi supOwnB0_29Strip.bRhoLoHi supOwnB0_29Strip.sRhoLo = some ⟨false, 2344486038450531377⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_29_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_29Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_29G0_head :
    checkSupportHGroupHeader ⟨21, 20⟩ supOwnB0_29G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_29B0_bds :
    computeSubcellBounds ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ ⟨245879371, 250000000⟩ ⟨false, 2344486038450531377⟩ ⟨47619, 50000⟩ ⟨1, 1⟩ supOwnB0_29B0 =
      some (⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩, ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩, ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩, ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_29B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_29B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 53168110279680⟩, ⟨false, 26917599947680929⟩), (⟨false, 56611046896703⟩, ⟨false, 26889798459318678⟩), (⟨false, 60041523437383⟩, ⟨false, 26862046359025857⟩), (⟨false, 63459581701290⟩, ⟨false, 26834343543533881⟩), (⟨false, 66865263349725⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_29B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_29B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3868997184691136⟩, ⟨false, 70716239943062666⟩), (⟨false, 3961240538855659⟩, ⟨false, 69007814704266279⟩), (⟨false, 4041567252942842⟩, ⟨false, 67365022860180456⟩), (⟨false, 4111003333932923⟩, ⟨false, 65784715968327254⟩), (⟨false, 4170508134883431⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_29B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_29B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3164483369102761⟩, ⟨false, 10746230700165314⟩), (⟨false, 3005226447975468⟩, ⟨false, 9653025967854169⟩), (⟨false, 2844725381557844⟩, ⟨false, 8675789566739682⟩), (⟨false, 2685247651628899⟩, ⟨false, 7801699150515526⟩), (⟨false, 2528538391750667⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_29B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_29B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1489592582449040⟩, ⟨false, 2264417837898393⟩), (⟨false, 1278268176162944⟩, ⟨false, 1847892292696522⟩), (⟨false, 1093999632176166⟩, ⟨false, 1509432522651866⟩), (⟨false, 934195051633431⟩, ⟨false, 1234120945007936⟩), (⟨false, 796224570961781⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_29B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_29B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 355528601677359⟩, ⟨false, 295123826533061⟩), (⟨false, 266640540731729⟩, ⟨false, 212083474774441⟩), (⟨false, 199593330667014⟩, ⟨false, 152623644229015⟩), (⟨false, 149175315598557⟩, ⟨false, 109983676500877⟩), (⟨false, 111355175282785⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_29B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_29B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 9092695595352⟩, ⟨false, 5172101213507⟩, ⟨false, 2951499451742⟩, ⟨false, 1689194754237⟩, ⟨false, 969301718786⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_29B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_29B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 766997123⟩, ⟨false, 243596286⟩, ⟨false, 77771930⟩, ⟨false, 24946140⟩, ⟨false, 8035374⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_29B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_29B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 24493823736⟩, ⟨false, 11126262570⟩, ⟨false, 5192646505⟩, ⟨false, 2483903363⟩, ⟨false, 1214097826⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_29B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c
      ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_29B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8953915175836049⟩, ⟨false, 8454005282557553⟩, ⟨false, 8011829181836418⟩, ⟨false, 7617858933975724⟩, ⟨false, 7264228514904717⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_29B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ ⟨245879371, 250000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨47619, 50000⟩ ⟨1, 1⟩ supOwnB0_29B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 53168110279680⟩, ⟨false, 26917599947680929⟩), (⟨false, 56611046896703⟩, ⟨false, 26889798459318678⟩), (⟨false, 60041523437383⟩, ⟨false, 26862046359025857⟩), (⟨false, 63459581701290⟩, ⟨false, 26834343543533881⟩), (⟨false, 66865263349725⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3868997184691136⟩, ⟨false, 70716239943062666⟩), (⟨false, 3961240538855659⟩, ⟨false, 69007814704266279⟩), (⟨false, 4041567252942842⟩, ⟨false, 67365022860180456⟩), (⟨false, 4111003333932923⟩, ⟨false, 65784715968327254⟩), (⟨false, 4170508134883431⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3164483369102761⟩, ⟨false, 10746230700165314⟩), (⟨false, 3005226447975468⟩, ⟨false, 9653025967854169⟩), (⟨false, 2844725381557844⟩, ⟨false, 8675789566739682⟩), (⟨false, 2685247651628899⟩, ⟨false, 7801699150515526⟩), (⟨false, 2528538391750667⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1489592582449040⟩, ⟨false, 2264417837898393⟩), (⟨false, 1278268176162944⟩, ⟨false, 1847892292696522⟩), (⟨false, 1093999632176166⟩, ⟨false, 1509432522651866⟩), (⟨false, 934195051633431⟩, ⟨false, 1234120945007936⟩), (⟨false, 796224570961781⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 355528601677359⟩, ⟨false, 295123826533061⟩), (⟨false, 266640540731729⟩, ⟨false, 212083474774441⟩), (⟨false, 199593330667014⟩, ⟨false, 152623644229015⟩), (⟨false, 149175315598557⟩, ⟨false, 109983676500877⟩), (⟨false, 111355175282785⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 9092695595352⟩, ⟨false, 5172101213507⟩, ⟨false, 2951499451742⟩, ⟨false, 1689194754237⟩, ⟨false, 969301718786⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 766997123⟩, ⟨false, 243596286⟩, ⟨false, 77771930⟩, ⟨false, 24946140⟩, ⟨false, 8035374⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 24493823736⟩, ⟨false, 11126262570⟩, ⟨false, 5192646505⟩, ⟨false, 2483903363⟩, ⟨false, 1214097826⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8953915175836049⟩, ⟨false, 8454005282557553⟩, ⟨false, 8011829181836418⟩, ⟨false, 7617858933975724⟩, ⟨false, 7264228514904717⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_29B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ ⟨245879371, 250000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2344486038450531377⟩ ⟨47619, 50000⟩ ⟨1, 1⟩ supOwnB0_29B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_29B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_29B0.lowPanels) (congrArg₂ List.append supOwnB0_29B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_29B0.lowPanels) (congrArg₂ List.append supOwnB0_29B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_29B0.lowPanels) (congrArg₂ List.append supOwnB0_29B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_29B0.lowPanels) (congrArg₂ List.append supOwnB0_29B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_29B0.lowPanels) (congrArg₂ List.append supOwnB0_29B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 70652277855756002⟩, ⟨false, 70652277855756002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_29B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_29B0.highPanels) (congrArg₂ List.append supOwnB0_29B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_29B0.highPanels) (congrArg₂ List.append supOwnB0_29B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_29B0.highPanels) (congrArg₂ List.append supOwnB0_29B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_29B0.highPanels) (congrArg₂ List.append supOwnB0_29B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ supOwnB0_29B0.c ⟨⟨false, 2344486038450531377⟩, ⟨false, 2344486038450531377⟩⟩ ⟨⟨false, 1416446419945554858⟩, ⟨false, 1416446419945554858⟩⟩ ⟨⟨false, 4329648069067082⟩, ⟨false, 4329648069067082⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_29B0.highPanels)) = [])))))))))
    supOwnB0_29B0_fin

private theorem supOwnB0_29G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨419, 400⟩ ⟨21, 20⟩ ⟨3, 1⟩ ⟨245879371, 250000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2344486038450531377⟩ supOwnB0_29G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_29G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_29B0] at hsc
  cases hsc with
  | head => exact supOwnB0_29B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_29Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_29Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_29_head supOwnB0_29_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_29G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_29G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_30_dbase :
    computeStripDBaseHi supOwnB0_30Strip.rhoLo supOwnB0_30Strip.rhoHi supOwnB0_30Strip.R
      supOwnB0_30Strip.bRhoHiHi supOwnB0_30Strip.bRhoLoHi supOwnB0_30Strip.sRhoLo = some ⟨false, 2346429269199802145⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_30_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_30Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_30G0_head :
    checkSupportHGroupHeader ⟨421, 400⟩ supOwnB0_30G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_30B0_bds :
    computeSubcellBounds ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ ⟨122837871, 125000000⟩ ⟨false, 2346429269199802145⟩ ⟨95011, 100000⟩ ⟨1, 1⟩ supOwnB0_30B0 =
      some (⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩, ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩, ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩, ⟨⟨false, 72422052814877105⟩, ⟨false, 72422052814877105⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_30B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c
      ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 72422052814877105⟩, ⟨false, 72422052814877105⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_30B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 54490939643998⟩, ⟨false, 26917599947680929⟩), (⟨false, 58019539661752⟩, ⟨false, 26889798459318678⟩), (⟨false, 61535369927535⟩, ⟨false, 26862046359025857⟩), (⟨false, 65038473280085⟩, ⟨false, 26834343543533881⟩), (⟨false, 68528892416419⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_30B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c
      ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 72422052814877105⟩, ⟨false, 72422052814877105⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_30B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3953651799859737⟩, ⟨false, 70716239943062666⟩), (⟨false, 4048028436161421⟩, ⟨false, 69007814704266279⟩), (⟨false, 4130231948403264⟩, ⟨false, 67365022860180456⟩), (⟨false, 4201310319269978⟩, ⟨false, 65784715968327254⟩), (⟨false, 4262242591252665⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_30B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c
      ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 72422052814877105⟩, ⟨false, 72422052814877105⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_30B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3220886102121327⟩, ⟨false, 10746230700165314⟩), (⟨false, 3058882605449991⟩, ⟨false, 9653025967854169⟩), (⟨false, 2895601620847300⟩, ⟨false, 8675789566739682⟩), (⟨false, 2733351334686419⟩, ⟨false, 7801699150515526⟩), (⟨false, 2573908520364423⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_30B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c
      ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 72422052814877105⟩, ⟨false, 72422052814877105⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_30B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1512485043584069⟩, ⟨false, 2264417837898393⟩), (⟨false, 1297917846095188⟩, ⟨false, 1847892292696522⟩), (⟨false, 1110818539244136⟩, ⟨false, 1509432522651866⟩), (⟨false, 948556835722233⟩, ⟨false, 1234120945007936⟩), (⟨false, 808463497707928⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_30B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c
      ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 72422052814877105⟩, ⟨false, 72422052814877105⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_30B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 361140225503870⟩, ⟨false, 295123826533061⟩), (⟨false, 270890506192611⟩, ⟨false, 212083474774441⟩), (⟨false, 202804597263616⟩, ⟨false, 152623644229015⟩), (⟨false, 151597112025131⟩, ⟨false, 109983676500877⟩), (⟨false, 113178704951616⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_30B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c
      ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_30B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 9226526457176⟩, ⟨false, 5251994990670⟩, ⟨false, 2999249001596⟩, ⟨false, 1717761200542⟩, ⟨false, 986406458628⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_30B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c
      ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_30B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 859126577⟩, ⟨false, 274096549⟩, ⟨false, 87917127⟩, ⟨false, 28334679⟩, ⟨false, 9171236⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_30B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c
      ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_30B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 26639509576⟩, ⟨false, 12105210770⟩, ⟨false, 5650090123⟩, ⟨false, 2703056545⟩, ⟨false, 1321719984⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_30B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c
      ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_30B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9065597909156035⟩, ⟨false, 8561726398583476⟩, ⟨false, 8115974101556500⟩, ⟨false, 7718970207912012⟩, ⟨false, 7362641195028413⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_30B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ ⟨122837871, 125000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨95011, 100000⟩ ⟨1, 1⟩ supOwnB0_30B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 54490939643998⟩, ⟨false, 26917599947680929⟩), (⟨false, 58019539661752⟩, ⟨false, 26889798459318678⟩), (⟨false, 61535369927535⟩, ⟨false, 26862046359025857⟩), (⟨false, 65038473280085⟩, ⟨false, 26834343543533881⟩), (⟨false, 68528892416419⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3953651799859737⟩, ⟨false, 70716239943062666⟩), (⟨false, 4048028436161421⟩, ⟨false, 69007814704266279⟩), (⟨false, 4130231948403264⟩, ⟨false, 67365022860180456⟩), (⟨false, 4201310319269978⟩, ⟨false, 65784715968327254⟩), (⟨false, 4262242591252665⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3220886102121327⟩, ⟨false, 10746230700165314⟩), (⟨false, 3058882605449991⟩, ⟨false, 9653025967854169⟩), (⟨false, 2895601620847300⟩, ⟨false, 8675789566739682⟩), (⟨false, 2733351334686419⟩, ⟨false, 7801699150515526⟩), (⟨false, 2573908520364423⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1512485043584069⟩, ⟨false, 2264417837898393⟩), (⟨false, 1297917846095188⟩, ⟨false, 1847892292696522⟩), (⟨false, 1110818539244136⟩, ⟨false, 1509432522651866⟩), (⟨false, 948556835722233⟩, ⟨false, 1234120945007936⟩), (⟨false, 808463497707928⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 361140225503870⟩, ⟨false, 295123826533061⟩), (⟨false, 270890506192611⟩, ⟨false, 212083474774441⟩), (⟨false, 202804597263616⟩, ⟨false, 152623644229015⟩), (⟨false, 151597112025131⟩, ⟨false, 109983676500877⟩), (⟨false, 113178704951616⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 9226526457176⟩, ⟨false, 5251994990670⟩, ⟨false, 2999249001596⟩, ⟨false, 1717761200542⟩, ⟨false, 986406458628⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 859126577⟩, ⟨false, 274096549⟩, ⟨false, 87917127⟩, ⟨false, 28334679⟩, ⟨false, 9171236⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 26639509576⟩, ⟨false, 12105210770⟩, ⟨false, 5650090123⟩, ⟨false, 2703056545⟩, ⟨false, 1321719984⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9065597909156035⟩, ⟨false, 8561726398583476⟩, ⟨false, 8115974101556500⟩, ⟨false, 7718970207912012⟩, ⟨false, 7362641195028413⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_30B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ ⟨122837871, 125000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2346429269199802145⟩ ⟨95011, 100000⟩ ⟨1, 1⟩ supOwnB0_30B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_30B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 72422052814877105⟩, ⟨false, 72422052814877105⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_30B0.lowPanels) (congrArg₂ List.append supOwnB0_30B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 72422052814877105⟩, ⟨false, 72422052814877105⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_30B0.lowPanels) (congrArg₂ List.append supOwnB0_30B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 72422052814877105⟩, ⟨false, 72422052814877105⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_30B0.lowPanels) (congrArg₂ List.append supOwnB0_30B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 72422052814877105⟩, ⟨false, 72422052814877105⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_30B0.lowPanels) (congrArg₂ List.append supOwnB0_30B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 72422052814877105⟩, ⟨false, 72422052814877105⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_30B0.lowPanels) (congrArg₂ List.append supOwnB0_30B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 72422052814877105⟩, ⟨false, 72422052814877105⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_30B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_30B0.highPanels) (congrArg₂ List.append supOwnB0_30B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_30B0.highPanels) (congrArg₂ List.append supOwnB0_30B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_30B0.highPanels) (congrArg₂ List.append supOwnB0_30B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_30B0.highPanels) (congrArg₂ List.append supOwnB0_30B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ supOwnB0_30B0.c ⟨⟨false, 2346429269199802145⟩, ⟨false, 2346429269199802145⟩⟩ ⟨⟨false, 1429622665712490255⟩, ⟨false, 1429622665712490255⟩⟩ ⟨⟨false, 4549272186322354⟩, ⟨false, 4549272186322354⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_30B0.highPanels)) = [])))))))))
    supOwnB0_30B0_fin

private theorem supOwnB0_30G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨21, 20⟩ ⟨421, 400⟩ ⟨3, 1⟩ ⟨122837871, 125000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2346429269199802145⟩ supOwnB0_30G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_30G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_30B0] at hsc
  cases hsc with
  | head => exact supOwnB0_30B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_30Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_30Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_30_head supOwnB0_30_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_30G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_30G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_31_dbase :
    computeStripDBaseHi supOwnB0_31Strip.rhoLo supOwnB0_31Strip.rhoHi supOwnB0_31Strip.R
      supOwnB0_31Strip.bRhoHiHi supOwnB0_31Strip.bRhoLoHi supOwnB0_31Strip.sRhoLo = some ⟨false, 2348373550260563608⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_31_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_31Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_31G0_head :
    checkSupportHGroupHeader ⟨211, 200⟩ supOwnB0_31G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_31B0_bds :
    computeSubcellBounds ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ ⟨981889363, 1000000000⟩ ⟨false, 2348373550260563608⟩ ⟨47393, 50000⟩ ⟨1, 1⟩ supOwnB0_31B0 =
      some (⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩, ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩, ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩, ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_31B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_31B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 55784156128544⟩, ⟨false, 26917599947680929⟩), (⟨false, 59396501831520⟩, ⟨false, 26889798459318678⟩), (⟨false, 62995775032713⟩, ⟨false, 26862046359025857⟩), (⟨false, 66582019586763⟩, ⟨false, 26834343543533881⟩), (⟨false, 70155279203236⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_31B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_31B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4036642750743017⟩, ⟨false, 70716239943062666⟩), (⟨false, 4133108440683741⟩, ⟨false, 69007814704266279⟩), (⟨false, 4217149590654869⟩, ⟨false, 67365022860180456⟩), (⟨false, 4289835655573470⟩, ⟨false, 65784715968327254⟩), (⟨false, 4352164878130847⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_31B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_31B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3276407845928315⟩, ⟨false, 10746230700165314⟩), (⟨false, 3111699563603628⟩, ⟨false, 9653025967854169⟩), (⟨false, 2945681055432783⟩, ⟨false, 8675789566739682⟩), (⟨false, 2780700584670898⟩, ⟨false, 7801699150515526⟩), (⟨false, 2618566074094198⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_31B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_31B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1534957079523808⟩, ⟨false, 2264417837898393⟩), (⟨false, 1317203248978350⟩, ⟨false, 1847892292696522⟩), (⟨false, 1127322758470846⟩, ⟨false, 1509432522651866⟩), (⟨false, 962647450335960⟩, ⟨false, 1234120945007936⟩), (⟨false, 820469270049147⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_31B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_31B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 366724070750867⟩, ⟨false, 295123826533061⟩), (⟨false, 275120732661501⟩, ⟨false, 212083474774441⟩), (⟨false, 206001894591660⟩, ⟨false, 152623644229015⟩), (⟨false, 154009061653551⟩, ⟨false, 109983676500877⟩), (⟨false, 114995321487331⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_31B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_31B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 9362344910133⟩, ⟨false, 5333128532146⟩, ⟨false, 3047771731496⟩, ⟨false, 1746809713601⟩, ⟨false, 1003811652219⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_31B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_31B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 962560171⟩, ⟨false, 308455578⟩, ⟨false, 99385611⟩, ⟨false, 32179060⟩, ⟨false, 10464787⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_31B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_31B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 28970769085⟩, ⟨false, 13168761955⟩, ⟨false, 6147179685⟩, ⟨false, 2941316480⟩, ⟨false, 1438810228⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_31B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c
      ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_31B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9178528055071140⟩, ⟨false, 8670574225746647⟩, ⟨false, 8221152718584539⟩, ⟨false, 7821043517123426⟩, ⟨false, 7461961239944870⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_31B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ ⟨981889363, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨47393, 50000⟩ ⟨1, 1⟩ supOwnB0_31B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 55784156128544⟩, ⟨false, 26917599947680929⟩), (⟨false, 59396501831520⟩, ⟨false, 26889798459318678⟩), (⟨false, 62995775032713⟩, ⟨false, 26862046359025857⟩), (⟨false, 66582019586763⟩, ⟨false, 26834343543533881⟩), (⟨false, 70155279203236⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4036642750743017⟩, ⟨false, 70716239943062666⟩), (⟨false, 4133108440683741⟩, ⟨false, 69007814704266279⟩), (⟨false, 4217149590654869⟩, ⟨false, 67365022860180456⟩), (⟨false, 4289835655573470⟩, ⟨false, 65784715968327254⟩), (⟨false, 4352164878130847⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3276407845928315⟩, ⟨false, 10746230700165314⟩), (⟨false, 3111699563603628⟩, ⟨false, 9653025967854169⟩), (⟨false, 2945681055432783⟩, ⟨false, 8675789566739682⟩), (⟨false, 2780700584670898⟩, ⟨false, 7801699150515526⟩), (⟨false, 2618566074094198⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1534957079523808⟩, ⟨false, 2264417837898393⟩), (⟨false, 1317203248978350⟩, ⟨false, 1847892292696522⟩), (⟨false, 1127322758470846⟩, ⟨false, 1509432522651866⟩), (⟨false, 962647450335960⟩, ⟨false, 1234120945007936⟩), (⟨false, 820469270049147⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 366724070750867⟩, ⟨false, 295123826533061⟩), (⟨false, 275120732661501⟩, ⟨false, 212083474774441⟩), (⟨false, 206001894591660⟩, ⟨false, 152623644229015⟩), (⟨false, 154009061653551⟩, ⟨false, 109983676500877⟩), (⟨false, 114995321487331⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 9362344910133⟩, ⟨false, 5333128532146⟩, ⟨false, 3047771731496⟩, ⟨false, 1746809713601⟩, ⟨false, 1003811652219⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 962560171⟩, ⟨false, 308455578⟩, ⟨false, 99385611⟩, ⟨false, 32179060⟩, ⟨false, 10464787⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 28970769085⟩, ⟨false, 13168761955⟩, ⟨false, 6147179685⟩, ⟨false, 2941316480⟩, ⟨false, 1438810228⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9178528055071140⟩, ⟨false, 8670574225746647⟩, ⟨false, 8221152718584539⟩, ⟨false, 7821043517123426⟩, ⟨false, 7461961239944870⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_31B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ ⟨981889363, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2348373550260563608⟩ ⟨47393, 50000⟩ ⟨1, 1⟩ supOwnB0_31B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_31B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_31B0.lowPanels) (congrArg₂ List.append supOwnB0_31B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_31B0.lowPanels) (congrArg₂ List.append supOwnB0_31B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_31B0.lowPanels) (congrArg₂ List.append supOwnB0_31B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_31B0.lowPanels) (congrArg₂ List.append supOwnB0_31B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_31B0.lowPanels) (congrArg₂ List.append supOwnB0_31B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 74151935859489849⟩, ⟨false, 74151935859489849⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_31B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_31B0.highPanels) (congrArg₂ List.append supOwnB0_31B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_31B0.highPanels) (congrArg₂ List.append supOwnB0_31B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_31B0.highPanels) (congrArg₂ List.append supOwnB0_31B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_31B0.highPanels) (congrArg₂ List.append supOwnB0_31B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ supOwnB0_31B0.c ⟨⟨false, 2348373550260563608⟩, ⟨false, 2348373550260563608⟩⟩ ⟨⟨false, 1442798911479425647⟩, ⟨false, 1442798911479425647⟩⟩ ⟨⟨false, 4769196835811403⟩, ⟨false, 4769196835811403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_31B0.highPanels)) = [])))))))))
    supOwnB0_31B0_fin

private theorem supOwnB0_31G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨421, 400⟩ ⟨211, 200⟩ ⟨3, 1⟩ ⟨981889363, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2348373550260563608⟩ supOwnB0_31G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_31G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_31B0] at hsc
  cases hsc with
  | head => exact supOwnB0_31B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_31Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_31Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_31_head supOwnB0_31_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_31G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_31G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen.Data.Finite15To19
