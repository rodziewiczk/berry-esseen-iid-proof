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

private theorem supOwnB0_16_dbase :
    computeStripDBaseHi supOwnB0_16Strip.rhoLo supOwnB0_16Strip.rhoHi supOwnB0_16Strip.R
      supOwnB0_16Strip.bRhoHiHi supOwnB0_16Strip.bRhoLoHi supOwnB0_16Strip.sRhoLo = some ⟨false, 2328978044022282990⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_16Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_16G0_head :
    checkSupportHGroupHeader ⟨103, 100⟩ supOwnB0_16G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_16B0_bds :
    computeSubcellBounds ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ ⟨990066443, 1000000000⟩ ⟨false, 2328978044022282990⟩ ⟨97087, 100000⟩ ⟨1, 1⟩ supOwnB0_16B0 =
      some (⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩, ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩, ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩, ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_16B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 41164199454290⟩, ⟨false, 26917599947680929⟩), (⟨false, 43829786972110⟩, ⟨false, 26889798459318678⟩), (⟨false, 46485724129545⟩, ⟨false, 26862046359025857⟩), (⟨false, 49132043297073⟩, ⟨false, 26834343543533881⟩), (⟨false, 51768776738117⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_16B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3114118909724364⟩, ⟨false, 70716239943062666⟩), (⟨false, 3187219026659264⟩, ⟨false, 69007814704266279⟩), (⟨false, 3250680899547852⟩, ⟨false, 67365022860180456⟩), (⟨false, 3305340092628082⟩, ⟨false, 65784715968327254⟩), (⟨false, 3351980266489625⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_16B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2668109844064030⟩, ⟨false, 10746230700165314⟩), (⟨false, 2533171956876602⟩, ⟨false, 9653025967854169⟩), (⟨false, 2397261127506101⟩, ⟨false, 8675789566739682⟩), (⟨false, 2262287915660223⟩, ⟨false, 7801699150515526⟩), (⟨false, 2129720646371924⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_16B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1292536901489120⟩, ⟨false, 2264417837898393⟩), (⟨false, 1109041888829442⟩, ⟨false, 1847892292696522⟩), (⟨false, 949077361478494⟩, ⟨false, 1509432522651866⟩), (⟨false, 810378630857492⟩, ⟨false, 1234120945007936⟩), (⟨false, 690651678314723⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_16B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 309373869773838⟩, ⟨false, 295123826533061⟩), (⟨false, 231733551915361⟩, ⟨false, 212083474774441⟩), (⟨false, 173252758638919⟩, ⟨false, 152623644229015⟩), (⟨false, 129335901560861⟩, ⟨false, 109983676500877⟩), (⟨false, 96435304228832⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_16B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8090010208933⟩, ⟨false, 4575267095371⟩, ⟨false, 2595845643353⟩, ⟨false, 1477056787598⟩, ⟨false, 842661736815⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_16B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 308127429⟩, ⟨false, 93900150⟩, ⟨false, 28742859⟩, ⟨false, 8833722⟩, ⟨false, 2724998⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_16B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 12734879333⟩, ⟨false, 5807342119⟩, ⟨false, 2719493869⟩, ⟨false, 1301693864⟩, ⟨false, 633951155⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c
      ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_16B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8098086498525373⟩, ⟨false, 7627550750093600⟩, ⟨false, 7211242986797148⟩, ⟨false, 6839967746909856⟩, ⟨false, 6506784305520904⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_16B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ ⟨990066443, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨97087, 100000⟩ ⟨1, 1⟩ supOwnB0_16B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 41164199454290⟩, ⟨false, 26917599947680929⟩), (⟨false, 43829786972110⟩, ⟨false, 26889798459318678⟩), (⟨false, 46485724129545⟩, ⟨false, 26862046359025857⟩), (⟨false, 49132043297073⟩, ⟨false, 26834343543533881⟩), (⟨false, 51768776738117⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3114118909724364⟩, ⟨false, 70716239943062666⟩), (⟨false, 3187219026659264⟩, ⟨false, 69007814704266279⟩), (⟨false, 3250680899547852⟩, ⟨false, 67365022860180456⟩), (⟨false, 3305340092628082⟩, ⟨false, 65784715968327254⟩), (⟨false, 3351980266489625⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2668109844064030⟩, ⟨false, 10746230700165314⟩), (⟨false, 2533171956876602⟩, ⟨false, 9653025967854169⟩), (⟨false, 2397261127506101⟩, ⟨false, 8675789566739682⟩), (⟨false, 2262287915660223⟩, ⟨false, 7801699150515526⟩), (⟨false, 2129720646371924⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1292536901489120⟩, ⟨false, 2264417837898393⟩), (⟨false, 1109041888829442⟩, ⟨false, 1847892292696522⟩), (⟨false, 949077361478494⟩, ⟨false, 1509432522651866⟩), (⟨false, 810378630857492⟩, ⟨false, 1234120945007936⟩), (⟨false, 690651678314723⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 309373869773838⟩, ⟨false, 295123826533061⟩), (⟨false, 231733551915361⟩, ⟨false, 212083474774441⟩), (⟨false, 173252758638919⟩, ⟨false, 152623644229015⟩), (⟨false, 129335901560861⟩, ⟨false, 109983676500877⟩), (⟨false, 96435304228832⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8090010208933⟩, ⟨false, 4575267095371⟩, ⟨false, 2595845643353⟩, ⟨false, 1477056787598⟩, ⟨false, 842661736815⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 308127429⟩, ⟨false, 93900150⟩, ⟨false, 28742859⟩, ⟨false, 8833722⟩, ⟨false, 2724998⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 12734879333⟩, ⟨false, 5807342119⟩, ⟨false, 2719493869⟩, ⟨false, 1301693864⟩, ⟨false, 633951155⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8098086498525373⟩, ⟨false, 7627550750093600⟩, ⟨false, 7211242986797148⟩, ⟨false, 6839967746909856⟩, ⟨false, 6506784305520904⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_16B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ ⟨990066443, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2328978044022282990⟩ ⟨97087, 100000⟩ ⟨1, 1⟩ supOwnB0_16B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_16B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_16B0.lowPanels) (congrArg₂ List.append supOwnB0_16B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_16B0.lowPanels) (congrArg₂ List.append supOwnB0_16B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_16B0.lowPanels) (congrArg₂ List.append supOwnB0_16B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_16B0.lowPanels) (congrArg₂ List.append supOwnB0_16B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_16B0.lowPanels) (congrArg₂ List.append supOwnB0_16B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 54575825630692197⟩, ⟨false, 54575825630692197⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_16B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_16B0.highPanels) (congrArg₂ List.append supOwnB0_16B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_16B0.highPanels) (congrArg₂ List.append supOwnB0_16B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_16B0.highPanels) (congrArg₂ List.append supOwnB0_16B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_16B0.highPanels) (congrArg₂ List.append supOwnB0_16B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ supOwnB0_16B0.c ⟨⟨false, 2328978044022282990⟩, ⟨false, 2328978044022282990⟩⟩ ⟨⟨false, 1311036453810071708⟩, ⟨false, 1311036453810071708⟩⟩ ⟨⟨false, 2583454928518670⟩, ⟨false, 2583454928518670⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_16B0.highPanels)) = [])))))))))
    supOwnB0_16B0_fin

private theorem supOwnB0_16G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨823, 800⟩ ⟨103, 100⟩ ⟨3, 1⟩ ⟨990066443, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2328978044022282990⟩ supOwnB0_16G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_16G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_16B0] at hsc
  cases hsc with
  | head => exact supOwnB0_16B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_16Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_16Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_16_head supOwnB0_16_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_16G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_16G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_17_dbase :
    computeStripDBaseHi supOwnB0_17Strip.rhoLo supOwnB0_17Strip.rhoHi supOwnB0_17Strip.R
      supOwnB0_17Strip.bRhoHiHi supOwnB0_17Strip.bRhoLoHi supOwnB0_17Strip.sRhoLo = some ⟨false, 2329945317494532023⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_17Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_17G0_head :
    checkSupportHGroupHeader ⟨33, 32⟩ supOwnB0_17G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_17B0_bds :
    computeSubcellBounds ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ ⟨989655419, 1000000000⟩ ⟨false, 2329945317494532023⟩ ⟨96969, 100000⟩ ⟨1, 1⟩ supOwnB0_17B0 =
      some (⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩, ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩, ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩, ⟨⟨false, 55710859735732142⟩, ⟨false, 55710859735732142⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c
      ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 55710859735732142⟩, ⟨false, 55710859735732142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_17B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 42010670928468⟩, ⟨false, 26917599947680929⟩), (⟨false, 44731074525654⟩, ⟨false, 26889798459318678⟩), (⟨false, 47441629667576⟩, ⟨false, 26862046359025857⟩), (⟨false, 50142369389549⟩, ⟨false, 26834343543533881⟩), (⟨false, 52833326617616⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c
      ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 55710859735732142⟩, ⟨false, 55710859735732142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_17B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3166292531156093⟩, ⟨false, 70716239943062666⟩), (⟨false, 3240725692620543⟩, ⟨false, 69007814704266279⟩), (⟨false, 3305363850474067⟩, ⟨false, 67365022860180456⟩), (⟨false, 3361055261562801⟩, ⟨false, 65784715968327254⟩), (⟨false, 3408595743680848⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c
      ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 55710859735732142⟩, ⟨false, 55710859735732142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_17B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2701956230592982⟩, ⟨false, 10746230700165314⟩), (⟨false, 2565357067958693⟩, ⟨false, 9653025967854169⟩), (⟨false, 2427766809680662⟩, ⟨false, 8675789566739682⟩), (⟨false, 2291120323327629⟩, ⟨false, 7801699150515526⟩), (⟨false, 2156904811506912⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c
      ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 55710859735732142⟩, ⟨false, 55710859735732142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_17B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1305661592756921⟩, ⟨false, 2264417837898393⟩), (⟨false, 1120317051621669⟩, ⟨false, 1847892292696522⟩), (⟨false, 958736813984861⟩, ⟨false, 1509432522651866⟩), (⟨false, 818634538875256⟩, ⟨false, 1234120945007936⟩), (⟨false, 697693976494360⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c
      ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 55710859735732142⟩, ⟨false, 55710859735732142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_17B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 312337947108417⟩, ⟨false, 295123826533061⟩), (⟨false, 233972776298725⟩, ⟨false, 212083474774441⟩), (⟨false, 174940633951370⟩, ⟨false, 152623644229015⟩), (⟨false, 130605862288119⟩, ⟨false, 109983676500877⟩), (⟨false, 97389390572130⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c
      ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_17B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8149288812840⟩, ⟨false, 4610462231018⟩, ⟨false, 2616764474453⟩, ⟨false, 1489501812874⟩, ⟨false, 850071488116⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c
      ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_17B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 326465254⟩, ⟨false, 99771184⟩, ⟨false, 30627685⟩, ⟨false, 9440215⟩, ⟨false, 2920539⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c
      ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_17B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 13251251731⟩, ⟨false, 6034452121⟩, ⟨false, 2823172509⟩, ⟨false, 1350769197⟩, ⟨false, 657948786⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c
      ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_17B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8149841232209650⟩, ⟨false, 7677543301212348⟩, ⟨false, 7259715210773682⟩, ⟨false, 6887069943950474⟩, ⟨false, 6552641448235030⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_17B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ ⟨989655419, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨96969, 100000⟩ ⟨1, 1⟩ supOwnB0_17B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 42010670928468⟩, ⟨false, 26917599947680929⟩), (⟨false, 44731074525654⟩, ⟨false, 26889798459318678⟩), (⟨false, 47441629667576⟩, ⟨false, 26862046359025857⟩), (⟨false, 50142369389549⟩, ⟨false, 26834343543533881⟩), (⟨false, 52833326617616⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3166292531156093⟩, ⟨false, 70716239943062666⟩), (⟨false, 3240725692620543⟩, ⟨false, 69007814704266279⟩), (⟨false, 3305363850474067⟩, ⟨false, 67365022860180456⟩), (⟨false, 3361055261562801⟩, ⟨false, 65784715968327254⟩), (⟨false, 3408595743680848⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2701956230592982⟩, ⟨false, 10746230700165314⟩), (⟨false, 2565357067958693⟩, ⟨false, 9653025967854169⟩), (⟨false, 2427766809680662⟩, ⟨false, 8675789566739682⟩), (⟨false, 2291120323327629⟩, ⟨false, 7801699150515526⟩), (⟨false, 2156904811506912⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1305661592756921⟩, ⟨false, 2264417837898393⟩), (⟨false, 1120317051621669⟩, ⟨false, 1847892292696522⟩), (⟨false, 958736813984861⟩, ⟨false, 1509432522651866⟩), (⟨false, 818634538875256⟩, ⟨false, 1234120945007936⟩), (⟨false, 697693976494360⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 312337947108417⟩, ⟨false, 295123826533061⟩), (⟨false, 233972776298725⟩, ⟨false, 212083474774441⟩), (⟨false, 174940633951370⟩, ⟨false, 152623644229015⟩), (⟨false, 130605862288119⟩, ⟨false, 109983676500877⟩), (⟨false, 97389390572130⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8149288812840⟩, ⟨false, 4610462231018⟩, ⟨false, 2616764474453⟩, ⟨false, 1489501812874⟩, ⟨false, 850071488116⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 326465254⟩, ⟨false, 99771184⟩, ⟨false, 30627685⟩, ⟨false, 9440215⟩, ⟨false, 2920539⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 13251251731⟩, ⟨false, 6034452121⟩, ⟨false, 2823172509⟩, ⟨false, 1350769197⟩, ⟨false, 657948786⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8149841232209650⟩, ⟨false, 7677543301212348⟩, ⟨false, 7259715210773682⟩, ⟨false, 6887069943950474⟩, ⟨false, 6552641448235030⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_17B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ ⟨989655419, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2329945317494532023⟩ ⟨96969, 100000⟩ ⟨1, 1⟩ supOwnB0_17B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_17B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 55710859735732142⟩, ⟨false, 55710859735732142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_17B0.lowPanels) (congrArg₂ List.append supOwnB0_17B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 55710859735732142⟩, ⟨false, 55710859735732142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_17B0.lowPanels) (congrArg₂ List.append supOwnB0_17B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 55710859735732142⟩, ⟨false, 55710859735732142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_17B0.lowPanels) (congrArg₂ List.append supOwnB0_17B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 55710859735732142⟩, ⟨false, 55710859735732142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_17B0.lowPanels) (congrArg₂ List.append supOwnB0_17B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 55710859735732142⟩, ⟨false, 55710859735732142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_17B0.lowPanels) (congrArg₂ List.append supOwnB0_17B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 55710859735732142⟩, ⟨false, 55710859735732142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_17B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_17B0.highPanels) (congrArg₂ List.append supOwnB0_17B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_17B0.highPanels) (congrArg₂ List.append supOwnB0_17B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_17B0.highPanels) (congrArg₂ List.append supOwnB0_17B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_17B0.highPanels) (congrArg₂ List.append supOwnB0_17B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ supOwnB0_17B0.c ⟨⟨false, 2329945317494532023⟩, ⟨false, 2329945317494532023⟩⟩ ⟨⟨false, 1317624576693539402⟩, ⟨false, 1317624576693539402⟩⟩ ⟨⟨false, 2692030532948382⟩, ⟨false, 2692030532948382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_17B0.highPanels)) = [])))))))))
    supOwnB0_17B0_fin

private theorem supOwnB0_17G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨103, 100⟩ ⟨33, 32⟩ ⟨3, 1⟩ ⟨989655419, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2329945317494532023⟩ supOwnB0_17G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_17G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_17B0] at hsc
  cases hsc with
  | head => exact supOwnB0_17B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_17Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_17Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_17_head supOwnB0_17_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_17G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_17G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_18_dbase :
    computeStripDBaseHi supOwnB0_18Strip.rhoLo supOwnB0_18Strip.rhoHi supOwnB0_18Strip.R
      supOwnB0_18Strip.bRhoHiHi supOwnB0_18Strip.bRhoLoHi supOwnB0_18Strip.sRhoLo = some ⟨false, 2330912853832884108⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_18Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_18G0_head :
    checkSupportHGroupHeader ⟨413, 400⟩ supOwnB0_18G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_18B0_bds :
    computeSubcellBounds ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ ⟨989244623, 1000000000⟩ ⟨false, 2330912853832884108⟩ ⟨24213, 25000⟩ ⟨1, 1⟩ supOwnB0_18B0 =
      some (⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩, ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩, ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩, ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_18B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 42840986678305⟩, ⟨false, 26917599947680929⟩), (⟨false, 45615160085679⟩, ⟨false, 26889798459318678⟩), (⟨false, 48379290717395⟩, ⟨false, 26862046359025857⟩), (⟨false, 51133412260912⟩, ⟨false, 26834343543533881⟩), (⟨false, 53877558292271⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_18B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3217649095522798⟩, ⟨false, 70716239943062666⟩), (⟨false, 3293392745142475⟩, ⟨false, 69007814704266279⟩), (⟨false, 3359187007457526⟩, ⟨false, 67365022860180456⟩), (⟨false, 3415892651138746⟩, ⟨false, 65784715968327254⟩), (⟨false, 3464317477801904⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_18B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2735344352681665⟩, ⟨false, 10746230700165314⟩), (⟨false, 2597105770236194⟩, ⟨false, 9653025967854169⟩), (⟨false, 2457858269962921⟩, ⟨false, 8675789566739682⟩), (⟨false, 2319560724121714⟩, ⟨false, 7801699150515526⟩), (⟨false, 2183718938642852⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_18B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1318663838558005⟩, ⟨false, 2264417837898393⟩), (⟨false, 1131486444709603⟩, ⟨false, 1847892292696522⟩), (⟨false, 968305135204952⟩, ⟨false, 1509432522651866⟩), (⟨false, 826812097381271⟩, ⟨false, 1234120945007936⟩), (⟨false, 704669037219394⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_18B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 315289702275874⟩, ⟨false, 295123826533061⟩), (⟨false, 236203026276826⟩, ⟨false, 212083474774441⟩), (⟨false, 176621987265140⟩, ⟨false, 152623644229015⟩), (⟨false, 131871092050527⟩, ⟨false, 109983676500877⟩), (⟨false, 98340050676940⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_18B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8209003308046⟩, ⟨false, 4645927992701⟩, ⟨false, 2637851275860⟩, ⟨false, 1502051050190⟩, ⟨false, 857545862263⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_18B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 345828346⟩, ⟨false, 105986671⟩, ⟨false, 32628432⟩, ⟨false, 10085765⟩, ⟨false, 3129248⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_18B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 13802983482⟩, ⟨false, 6276720468⟩, ⟨false, 2933509911⟩, ⟨false, 1402854451⟩, ⟨false, 683350452⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c
      ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_18B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8201809569025274⟩, ⟨false, 7727740733502377⟩, ⟨false, 7308386579878564⟩, ⟨false, 6934367625213012⟩, ⟨false, 6598691825416115⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_18B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ ⟨989244623, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨24213, 25000⟩ ⟨1, 1⟩ supOwnB0_18B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 42840986678305⟩, ⟨false, 26917599947680929⟩), (⟨false, 45615160085679⟩, ⟨false, 26889798459318678⟩), (⟨false, 48379290717395⟩, ⟨false, 26862046359025857⟩), (⟨false, 51133412260912⟩, ⟨false, 26834343543533881⟩), (⟨false, 53877558292271⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3217649095522798⟩, ⟨false, 70716239943062666⟩), (⟨false, 3293392745142475⟩, ⟨false, 69007814704266279⟩), (⟨false, 3359187007457526⟩, ⟨false, 67365022860180456⟩), (⟨false, 3415892651138746⟩, ⟨false, 65784715968327254⟩), (⟨false, 3464317477801904⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2735344352681665⟩, ⟨false, 10746230700165314⟩), (⟨false, 2597105770236194⟩, ⟨false, 9653025967854169⟩), (⟨false, 2457858269962921⟩, ⟨false, 8675789566739682⟩), (⟨false, 2319560724121714⟩, ⟨false, 7801699150515526⟩), (⟨false, 2183718938642852⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1318663838558005⟩, ⟨false, 2264417837898393⟩), (⟨false, 1131486444709603⟩, ⟨false, 1847892292696522⟩), (⟨false, 968305135204952⟩, ⟨false, 1509432522651866⟩), (⟨false, 826812097381271⟩, ⟨false, 1234120945007936⟩), (⟨false, 704669037219394⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 315289702275874⟩, ⟨false, 295123826533061⟩), (⟨false, 236203026276826⟩, ⟨false, 212083474774441⟩), (⟨false, 176621987265140⟩, ⟨false, 152623644229015⟩), (⟨false, 131871092050527⟩, ⟨false, 109983676500877⟩), (⟨false, 98340050676940⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8209003308046⟩, ⟨false, 4645927992701⟩, ⟨false, 2637851275860⟩, ⟨false, 1502051050190⟩, ⟨false, 857545862263⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 345828346⟩, ⟨false, 105986671⟩, ⟨false, 32628432⟩, ⟨false, 10085765⟩, ⟨false, 3129248⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 13802983482⟩, ⟨false, 6276720468⟩, ⟨false, 2933509911⟩, ⟨false, 1402854451⟩, ⟨false, 683350452⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8201809569025274⟩, ⟨false, 7727740733502377⟩, ⟨false, 7308386579878564⟩, ⟨false, 6934367625213012⟩, ⟨false, 6598691825416115⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_18B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ ⟨989244623, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2330912853832884108⟩ ⟨24213, 25000⟩ ⟨1, 1⟩ supOwnB0_18B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_18B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_18B0.lowPanels) (congrArg₂ List.append supOwnB0_18B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_18B0.lowPanels) (congrArg₂ List.append supOwnB0_18B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_18B0.lowPanels) (congrArg₂ List.append supOwnB0_18B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_18B0.lowPanels) (congrArg₂ List.append supOwnB0_18B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_18B0.lowPanels) (congrArg₂ List.append supOwnB0_18B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 56823985206036060⟩, ⟨false, 56823985206036060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_18B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_18B0.highPanels) (congrArg₂ List.append supOwnB0_18B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_18B0.highPanels) (congrArg₂ List.append supOwnB0_18B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_18B0.highPanels) (congrArg₂ List.append supOwnB0_18B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_18B0.highPanels) (congrArg₂ List.append supOwnB0_18B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ supOwnB0_18B0.c ⟨⟨false, 2330912853832884108⟩, ⟨false, 2330912853832884108⟩⟩ ⟨⟨false, 1324212699577007100⟩, ⟨false, 1324212699577007100⟩⟩ ⟨⟨false, 2800680949911591⟩, ⟨false, 2800680949911591⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_18B0.highPanels)) = [])))))))))
    supOwnB0_18B0_fin

private theorem supOwnB0_18G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨33, 32⟩ ⟨413, 400⟩ ⟨3, 1⟩ ⟨989244623, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2330912853832884108⟩ supOwnB0_18G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_18G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_18B0] at hsc
  cases hsc with
  | head => exact supOwnB0_18B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_18Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_18Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_18_head supOwnB0_18_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_18G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_18G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_19_dbase :
    computeStripDBaseHi supOwnB0_19Strip.rhoLo supOwnB0_19Strip.rhoHi supOwnB0_19Strip.R
      supOwnB0_19Strip.bRhoHiHi supOwnB0_19Strip.bRhoLoHi supOwnB0_19Strip.sRhoLo = some ⟨false, 2331880655343182252⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_19Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_19G0_head :
    checkSupportHGroupHeader ⟨827, 800⟩ supOwnB0_19G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_19B0_bds :
    computeSubcellBounds ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ ⟨988834057, 1000000000⟩ ⟨false, 2331880655343182252⟩ ⟨19347, 20000⟩ ⟨1, 1⟩ supOwnB0_19B0 =
      some (⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩, ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩, ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩, ⟨⟨false, 57916464192685046⟩, ⟨false, 57916464192685046⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c
      ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 57916464192685046⟩, ⟨false, 57916464192685046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_19B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 43656067777863⟩, ⟨false, 26917599947680929⟩), (⟨false, 46483024379293⟩, ⟨false, 26889798459318678⟩), (⟨false, 49299747444312⟩, ⟨false, 26862046359025857⟩), (⟨false, 52106271300570⟩, ⟨false, 26834343543533881⟩), (⟨false, 54902630162194⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c
      ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 57916464192685046⟩, ⟨false, 57916464192685046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_19B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3268227793860433⟩, ⟨false, 70716239943062666⟩), (⟨false, 3345260533736149⟩, ⟨false, 69007814704266279⟩), (⟨false, 3412191769216182⟩, ⟨false, 67365022860180456⟩), (⟨false, 3469894604331462⟩, ⟨false, 65784715968327254⟩), (⟨false, 3519188662329265⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c
      ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 57916464192685046⟩, ⟨false, 57916464192685046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_19B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2768297019476703⟩, ⟨false, 10746230700165314⟩), (⟨false, 2628440084288364⟩, ⟨false, 9653025967854169⟩), (⟨false, 2487556706766253⟩, ⟨false, 8675789566739682⟩), (⟨false, 2347629445561920⟩, ⟨false, 7801699150515526⟩), (⟨false, 2210182460680884⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c
      ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 57916464192685046⟩, ⟨false, 57916464192685046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_19B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1331547242019675⟩, ⟨false, 2264417837898393⟩), (⟨false, 1142553183074584⟩, ⟨false, 1847892292696522⟩), (⟨false, 977785010825508⟩, ⟨false, 1509432522651866⟩), (⟨false, 834913616623960⟩, ⟨false, 1234120945007936⟩), (⟨false, 711578843903676⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c
      ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 57916464192685046⟩, ⟨false, 57916464192685046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_19B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 318229551337398⟩, ⟨false, 295123826533061⟩), (⟨false, 238424614283449⟩, ⟨false, 212083474774441⟩), (⟨false, 178297052795423⟩, ⟨false, 152623644229015⟩), (⟨false, 133131766186106⟩, ⟨false, 109983676500877⟩), (⟨false, 99287415660492⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c
      ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_19B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8269157002892⟩, ⟨false, 4681666510968⟩, ⟨false, 2659107418952⟩, ⟨false, 1514705381697⟩, ⟨false, 865085426270⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c
      ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_19B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 366291442⟩, ⟨false, 112570039⟩, ⟨false, 34752750⟩, ⟨false, 10772937⟩, ⟨false, 3352005⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c
      ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_19B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 14385713316⟩, ⟨false, 6553776876⟩, ⟨false, 3066701662⟩, ⟨false, 1467712938⟩, ⟨false, 715366870⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c
      ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_19B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8253994389876846⟩, ⟨false, 7778145110093072⟩, ⟨false, 7357258534830997⟩, ⟨false, 6981861767053718⟩, ⟨false, 6644936070064194⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_19B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ ⟨988834057, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨19347, 20000⟩ ⟨1, 1⟩ supOwnB0_19B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 43656067777863⟩, ⟨false, 26917599947680929⟩), (⟨false, 46483024379293⟩, ⟨false, 26889798459318678⟩), (⟨false, 49299747444312⟩, ⟨false, 26862046359025857⟩), (⟨false, 52106271300570⟩, ⟨false, 26834343543533881⟩), (⟨false, 54902630162194⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3268227793860433⟩, ⟨false, 70716239943062666⟩), (⟨false, 3345260533736149⟩, ⟨false, 69007814704266279⟩), (⟨false, 3412191769216182⟩, ⟨false, 67365022860180456⟩), (⟨false, 3469894604331462⟩, ⟨false, 65784715968327254⟩), (⟨false, 3519188662329265⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2768297019476703⟩, ⟨false, 10746230700165314⟩), (⟨false, 2628440084288364⟩, ⟨false, 9653025967854169⟩), (⟨false, 2487556706766253⟩, ⟨false, 8675789566739682⟩), (⟨false, 2347629445561920⟩, ⟨false, 7801699150515526⟩), (⟨false, 2210182460680884⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1331547242019675⟩, ⟨false, 2264417837898393⟩), (⟨false, 1142553183074584⟩, ⟨false, 1847892292696522⟩), (⟨false, 977785010825508⟩, ⟨false, 1509432522651866⟩), (⟨false, 834913616623960⟩, ⟨false, 1234120945007936⟩), (⟨false, 711578843903676⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 318229551337398⟩, ⟨false, 295123826533061⟩), (⟨false, 238424614283449⟩, ⟨false, 212083474774441⟩), (⟨false, 178297052795423⟩, ⟨false, 152623644229015⟩), (⟨false, 133131766186106⟩, ⟨false, 109983676500877⟩), (⟨false, 99287415660492⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8269157002892⟩, ⟨false, 4681666510968⟩, ⟨false, 2659107418952⟩, ⟨false, 1514705381697⟩, ⟨false, 865085426270⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 366291442⟩, ⟨false, 112570039⟩, ⟨false, 34752750⟩, ⟨false, 10772937⟩, ⟨false, 3352005⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 14385713316⟩, ⟨false, 6553776876⟩, ⟨false, 3066701662⟩, ⟨false, 1467712938⟩, ⟨false, 715366870⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8253994389876846⟩, ⟨false, 7778145110093072⟩, ⟨false, 7357258534830997⟩, ⟨false, 6981861767053718⟩, ⟨false, 6644936070064194⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_19B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ ⟨988834057, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2331880655343182252⟩ ⟨19347, 20000⟩ ⟨1, 1⟩ supOwnB0_19B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_19B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 57916464192685046⟩, ⟨false, 57916464192685046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_19B0.lowPanels) (congrArg₂ List.append supOwnB0_19B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 57916464192685046⟩, ⟨false, 57916464192685046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_19B0.lowPanels) (congrArg₂ List.append supOwnB0_19B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 57916464192685046⟩, ⟨false, 57916464192685046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_19B0.lowPanels) (congrArg₂ List.append supOwnB0_19B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 57916464192685046⟩, ⟨false, 57916464192685046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_19B0.lowPanels) (congrArg₂ List.append supOwnB0_19B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 57916464192685046⟩, ⟨false, 57916464192685046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_19B0.lowPanels) (congrArg₂ List.append supOwnB0_19B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 57916464192685046⟩, ⟨false, 57916464192685046⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_19B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_19B0.highPanels) (congrArg₂ List.append supOwnB0_19B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_19B0.highPanels) (congrArg₂ List.append supOwnB0_19B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_19B0.highPanels) (congrArg₂ List.append supOwnB0_19B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_19B0.highPanels) (congrArg₂ List.append supOwnB0_19B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ supOwnB0_19B0.c ⟨⟨false, 2331880655343182252⟩, ⟨false, 2331880655343182252⟩⟩ ⟨⟨false, 1330800822460474799⟩, ⟨false, 1330800822460474799⟩⟩ ⟨⟨false, 2909406070733680⟩, ⟨false, 2909406070733680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_19B0.highPanels)) = [])))))))))
    supOwnB0_19B0_fin

private theorem supOwnB0_19G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨413, 400⟩ ⟨827, 800⟩ ⟨3, 1⟩ ⟨988834057, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2331880655343182252⟩ supOwnB0_19G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_19G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_19B0] at hsc
  cases hsc with
  | head => exact supOwnB0_19B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_19Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_19Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_19_head supOwnB0_19_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_19G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_19G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_20_dbase :
    computeStripDBaseHi supOwnB0_20Strip.rhoLo supOwnB0_20Strip.rhoHi supOwnB0_20Strip.R
      supOwnB0_20Strip.bRhoHiHi supOwnB0_20Strip.bRhoLoHi supOwnB0_20Strip.sRhoLo = some ⟨false, 2332848719719583447⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_20Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_20G0_head :
    checkSupportHGroupHeader ⟨207, 200⟩ supOwnB0_20G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_20B0_bds :
    computeSubcellBounds ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ ⟨988423719, 1000000000⟩ ⟨false, 2332848719719583447⟩ ⟨48309, 50000⟩ ⟨1, 1⟩ supOwnB0_20B0 =
      some (⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩, ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩, ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩, ⟨⟨false, 58989445234354113⟩, ⟨false, 58989445234354113⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c
      ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 58989445234354113⟩, ⟨false, 58989445234354113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_20B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 44456753282857⟩, ⟨false, 26917599947680929⟩), (⟨false, 47335560803110⟩, ⟨false, 26889798459318678⟩), (⟨false, 50203947390082⟩, ⟨false, 26862046359025857⟩), (⟨false, 53061948000356⟩, ⟨false, 26834343543533881⟩), (⟨false, 55909597474864⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c
      ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 58989445234354113⟩, ⟨false, 58989445234354113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_20B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3318064895409106⟩, ⟨false, 70716239943062666⟩), (⟨false, 3396366391871992⟩, ⟨false, 69007814704266279⟩), (⟨false, 3464416433077359⟩, ⟨false, 67365022860180456⟩), (⟨false, 3523100286236138⟩, ⟨false, 65784715968327254⟩), (⟨false, 3573249242553185⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c
      ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 58989445234354113⟩, ⟨false, 58989445234354113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_20B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2800832965829393⟩, ⟨false, 10746230700165314⟩), (⟨false, 2659378042970826⟩, ⟨false, 9653025967854169⟩), (⟨false, 2516879412558062⟩, ⟨false, 8675789566739682⟩), (⟨false, 2375343015374042⟩, ⟨false, 7801699150515526⟩), (⟨false, 2236311128139135⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c
      ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 58989445234354113⟩, ⟨false, 58989445234354113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_20B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1344315263433916⟩, ⟨false, 2264417837898393⟩), (⟨false, 1153520257792910⟩, ⟨false, 1847892292696522⟩), (⟨false, 987179019348527⟩, ⟨false, 1509432522651866⟩), (⟨false, 842941314350727⟩, ⟨false, 1234120945007936⟩), (⟨false, 718425300294322⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c
      ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 58989445234354113⟩, ⟨false, 58989445234354113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_20B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 321157900003435⟩, ⟨false, 295123826533061⟩), (⟨false, 240637844988936⟩, ⟨false, 212083474774441⟩), (⟨false, 179966058945899⟩, ⟨false, 152623644229015⟩), (⟨false, 134388055689586⟩, ⟨false, 109983676500877⟩), (⟨false, 100231613398361⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c
      ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_20B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8329753273169⟩, ⟨false, 4717679957970⟩, ⟨false, 2680534300851⟩, ⟨false, 1527465705584⟩, ⟨false, 872690757157⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c
      ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_20B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 387910150⟩, ⟨false, 119541365⟩, ⟨false, 37007786⟩, ⟨false, 11504267⟩, ⟨false, 3589703⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c
      ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_20B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 14968876437⟩, ⟨false, 6812723560⟩, ⟨false, 3185721591⟩, ⟨false, 1524292974⟩, ⟨false, 743101648⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c
      ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_20B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8306398594790301⟩, ⟨false, 7828758470710973⟩, ⟨false, 7406332455538896⟩, ⟨false, 7029553253714717⟩, ⟨false, 6691374697748917⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_20B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ ⟨988423719, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨48309, 50000⟩ ⟨1, 1⟩ supOwnB0_20B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 44456753282857⟩, ⟨false, 26917599947680929⟩), (⟨false, 47335560803110⟩, ⟨false, 26889798459318678⟩), (⟨false, 50203947390082⟩, ⟨false, 26862046359025857⟩), (⟨false, 53061948000356⟩, ⟨false, 26834343543533881⟩), (⟨false, 55909597474864⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3318064895409106⟩, ⟨false, 70716239943062666⟩), (⟨false, 3396366391871992⟩, ⟨false, 69007814704266279⟩), (⟨false, 3464416433077359⟩, ⟨false, 67365022860180456⟩), (⟨false, 3523100286236138⟩, ⟨false, 65784715968327254⟩), (⟨false, 3573249242553185⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2800832965829393⟩, ⟨false, 10746230700165314⟩), (⟨false, 2659378042970826⟩, ⟨false, 9653025967854169⟩), (⟨false, 2516879412558062⟩, ⟨false, 8675789566739682⟩), (⟨false, 2375343015374042⟩, ⟨false, 7801699150515526⟩), (⟨false, 2236311128139135⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1344315263433916⟩, ⟨false, 2264417837898393⟩), (⟨false, 1153520257792910⟩, ⟨false, 1847892292696522⟩), (⟨false, 987179019348527⟩, ⟨false, 1509432522651866⟩), (⟨false, 842941314350727⟩, ⟨false, 1234120945007936⟩), (⟨false, 718425300294322⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 321157900003435⟩, ⟨false, 295123826533061⟩), (⟨false, 240637844988936⟩, ⟨false, 212083474774441⟩), (⟨false, 179966058945899⟩, ⟨false, 152623644229015⟩), (⟨false, 134388055689586⟩, ⟨false, 109983676500877⟩), (⟨false, 100231613398361⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8329753273169⟩, ⟨false, 4717679957970⟩, ⟨false, 2680534300851⟩, ⟨false, 1527465705584⟩, ⟨false, 872690757157⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 387910150⟩, ⟨false, 119541365⟩, ⟨false, 37007786⟩, ⟨false, 11504267⟩, ⟨false, 3589703⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 14968876437⟩, ⟨false, 6812723560⟩, ⟨false, 3185721591⟩, ⟨false, 1524292974⟩, ⟨false, 743101648⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8306398594790301⟩, ⟨false, 7828758470710973⟩, ⟨false, 7406332455538896⟩, ⟨false, 7029553253714717⟩, ⟨false, 6691374697748917⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_20B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ ⟨988423719, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2332848719719583447⟩ ⟨48309, 50000⟩ ⟨1, 1⟩ supOwnB0_20B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_20B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 58989445234354113⟩, ⟨false, 58989445234354113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_20B0.lowPanels) (congrArg₂ List.append supOwnB0_20B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 58989445234354113⟩, ⟨false, 58989445234354113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_20B0.lowPanels) (congrArg₂ List.append supOwnB0_20B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 58989445234354113⟩, ⟨false, 58989445234354113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_20B0.lowPanels) (congrArg₂ List.append supOwnB0_20B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 58989445234354113⟩, ⟨false, 58989445234354113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_20B0.lowPanels) (congrArg₂ List.append supOwnB0_20B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 58989445234354113⟩, ⟨false, 58989445234354113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_20B0.lowPanels) (congrArg₂ List.append supOwnB0_20B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 58989445234354113⟩, ⟨false, 58989445234354113⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_20B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_20B0.highPanels) (congrArg₂ List.append supOwnB0_20B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_20B0.highPanels) (congrArg₂ List.append supOwnB0_20B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_20B0.highPanels) (congrArg₂ List.append supOwnB0_20B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_20B0.highPanels) (congrArg₂ List.append supOwnB0_20B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ supOwnB0_20B0.c ⟨⟨false, 2332848719719583447⟩, ⟨false, 2332848719719583447⟩⟩ ⟨⟨false, 1337388945343942497⟩, ⟨false, 1337388945343942497⟩⟩ ⟨⟨false, 3018206040179188⟩, ⟨false, 3018206040179188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_20B0.highPanels)) = [])))))))))
    supOwnB0_20B0_fin

private theorem supOwnB0_20G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨827, 800⟩ ⟨207, 200⟩ ⟨3, 1⟩ ⟨988423719, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2332848719719583447⟩ supOwnB0_20G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_20G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_20B0] at hsc
  cases hsc with
  | head => exact supOwnB0_20B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_20Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_20Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_20_head supOwnB0_20_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_20G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_20G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_21_dbase :
    computeStripDBaseHi supOwnB0_21Strip.rhoLo supOwnB0_21Strip.rhoHi supOwnB0_21Strip.R
      supOwnB0_21Strip.bRhoHiHi supOwnB0_21Strip.bRhoLoHi supOwnB0_21Strip.sRhoLo = some ⟨false, 2333817049267930700⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_21Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_21G0_head :
    checkSupportHGroupHeader ⟨829, 800⟩ supOwnB0_21G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_21B0_bds :
    computeSubcellBounds ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ ⟨988013611, 1000000000⟩ ⟨false, 2333817049267930700⟩ ⟨96501, 100000⟩ ⟨1, 1⟩ supOwnB0_21B0 =
      some (⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩, ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩, ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩, ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_21B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 45243806740679⟩, ⟨false, 26917599947680929⟩), (⟨false, 48173582354938⟩, ⟨false, 26889798459318678⟩), (⟨false, 51092752824828⟩, ⟨false, 26862046359025857⟩), (⟨false, 54001353725120⟩, ⟨false, 26834343543533881⟩), (⟨false, 56899420512923⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_21B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3367193827579034⟩, ⟨false, 70716239943062666⟩), (⟨false, 3446744725209900⟩, ⟨false, 69007814704266279⟩), (⟨false, 3515896286116135⟩, ⟨false, 67365022860180456⟩), (⟨false, 3575545781201701⟩, ⟨false, 65784715968327254⟩), (⟨false, 3626536016954181⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_21B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2832961892687941⟩, ⟨false, 10746230700165314⟩), (⟨false, 2689929221714132⟩, ⟨false, 9653025967854169⟩), (⟨false, 2545835788705233⟩, ⟨false, 8675789566739682⟩), (⟨false, 2402710619629196⟩, ⟨false, 7801699150515526⟩), (⟨false, 2262113877743666⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_21B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1356971171878565⟩, ⟨false, 2264417837898393⟩), (⟨false, 1164390494573581⟩, ⟨false, 1847892292696522⟩), (⟨false, 996489596654674⟩, ⟨false, 1509432522651866⟩), (⟨false, 850897285591852⟩, ⟨false, 1234120945007936⟩), (⟨false, 725210204757769⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_21B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 324075132378874⟩, ⟨false, 295123826533061⟩), (⟨false, 242843006844387⟩, ⟨false, 212083474774441⟩), (⟨false, 181629221968635⟩, ⟨false, 152623644229015⟩), (⟨false, 135640122466285⟩, ⟨false, 109983676500877⟩), (⟨false, 101172764976300⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_21B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8390795482555⟩, ⟨false, 4753970500763⟩, ⟨false, 2702133316997⟩, ⟨false, 1540332919874⟩, ⟨false, 880362432396⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_21B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 410751212⟩, ⟨false, 126923560⟩, ⟨false, 39401467⟩, ⟨false, 12282511⟩, ⟨false, 3843306⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_21B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 15587680515⟩, ⟨false, 7087256897⟩, ⟨false, 3311723448⟩, ⟨false, 1584087396⟩, ⟨false, 772360711⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c
      ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_21B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8359025614757392⟩, ⟨false, 7879583326649669⟩, ⟨false, 7455610140624441⟩, ⟨false, 7077443342371388⟩, ⟨false, 6738008558180084⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_21B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ ⟨988013611, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨96501, 100000⟩ ⟨1, 1⟩ supOwnB0_21B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 45243806740679⟩, ⟨false, 26917599947680929⟩), (⟨false, 48173582354938⟩, ⟨false, 26889798459318678⟩), (⟨false, 51092752824828⟩, ⟨false, 26862046359025857⟩), (⟨false, 54001353725120⟩, ⟨false, 26834343543533881⟩), (⟨false, 56899420512923⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3367193827579034⟩, ⟨false, 70716239943062666⟩), (⟨false, 3446744725209900⟩, ⟨false, 69007814704266279⟩), (⟨false, 3515896286116135⟩, ⟨false, 67365022860180456⟩), (⟨false, 3575545781201701⟩, ⟨false, 65784715968327254⟩), (⟨false, 3626536016954181⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2832961892687941⟩, ⟨false, 10746230700165314⟩), (⟨false, 2689929221714132⟩, ⟨false, 9653025967854169⟩), (⟨false, 2545835788705233⟩, ⟨false, 8675789566739682⟩), (⟨false, 2402710619629196⟩, ⟨false, 7801699150515526⟩), (⟨false, 2262113877743666⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1356971171878565⟩, ⟨false, 2264417837898393⟩), (⟨false, 1164390494573581⟩, ⟨false, 1847892292696522⟩), (⟨false, 996489596654674⟩, ⟨false, 1509432522651866⟩), (⟨false, 850897285591852⟩, ⟨false, 1234120945007936⟩), (⟨false, 725210204757769⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 324075132378874⟩, ⟨false, 295123826533061⟩), (⟨false, 242843006844387⟩, ⟨false, 212083474774441⟩), (⟨false, 181629221968635⟩, ⟨false, 152623644229015⟩), (⟨false, 135640122466285⟩, ⟨false, 109983676500877⟩), (⟨false, 101172764976300⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8390795482555⟩, ⟨false, 4753970500763⟩, ⟨false, 2702133316997⟩, ⟨false, 1540332919874⟩, ⟨false, 880362432396⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 410751212⟩, ⟨false, 126923560⟩, ⟨false, 39401467⟩, ⟨false, 12282511⟩, ⟨false, 3843306⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 15587680515⟩, ⟨false, 7087256897⟩, ⟨false, 3311723448⟩, ⟨false, 1584087396⟩, ⟨false, 772360711⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8359025614757392⟩, ⟨false, 7879583326649669⟩, ⟨false, 7455610140624441⟩, ⟨false, 7077443342371388⟩, ⟨false, 6738008558180084⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_21B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ ⟨988013611, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2333817049267930700⟩ ⟨96501, 100000⟩ ⟨1, 1⟩ supOwnB0_21B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_21B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_21B0.lowPanels) (congrArg₂ List.append supOwnB0_21B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_21B0.lowPanels) (congrArg₂ List.append supOwnB0_21B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_21B0.lowPanels) (congrArg₂ List.append supOwnB0_21B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_21B0.lowPanels) (congrArg₂ List.append supOwnB0_21B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_21B0.lowPanels) (congrArg₂ List.append supOwnB0_21B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 60043972577798577⟩, ⟨false, 60043972577798577⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_21B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_21B0.highPanels) (congrArg₂ List.append supOwnB0_21B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_21B0.highPanels) (congrArg₂ List.append supOwnB0_21B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_21B0.highPanels) (congrArg₂ List.append supOwnB0_21B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_21B0.highPanels) (congrArg₂ List.append supOwnB0_21B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ supOwnB0_21B0.c ⟨⟨false, 2333817049267930700⟩, ⟨false, 2333817049267930700⟩⟩ ⟨⟨false, 1343977068227410191⟩, ⟨false, 1343977068227410191⟩⟩ ⟨⟨false, 3127080749658537⟩, ⟨false, 3127080749658537⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_21B0.highPanels)) = [])))))))))
    supOwnB0_21B0_fin

private theorem supOwnB0_21G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨207, 200⟩ ⟨829, 800⟩ ⟨3, 1⟩ ⟨988013611, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2333817049267930700⟩ supOwnB0_21G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_21G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_21B0] at hsc
  cases hsc with
  | head => exact supOwnB0_21B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_21Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_21Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_21_head supOwnB0_21_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_21G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_21G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_22_dbase :
    computeStripDBaseHi supOwnB0_22Strip.rhoLo supOwnB0_22Strip.rhoHi supOwnB0_22Strip.R
      supOwnB0_22Strip.bRhoHiHi supOwnB0_22Strip.bRhoLoHi supOwnB0_22Strip.sRhoLo = some ⟨false, 2334785640529459500⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_22Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_22G0_head :
    checkSupportHGroupHeader ⟨83, 80⟩ supOwnB0_22G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_22B0_bds :
    computeSubcellBounds ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ ⟨98760373, 100000000⟩ ⟨false, 2334785640529459500⟩ ⟨19277, 20000⟩ ⟨1, 1⟩ supOwnB0_22B0 =
      some (⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩, ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩, ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩, ⟨⟨false, 61081003969078237⟩, ⟨false, 61081003969078237⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c
      ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 61081003969078237⟩, ⟨false, 61081003969078237⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_22B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 46017929109299⟩, ⟨false, 26917599947680929⟩), (⟨false, 48997835389455⟩, ⟨false, 26889798459318678⟩), (⟨false, 51966955336335⟩, ⟨false, 26862046359025857⟩), (⟨false, 54925325132765⟩, ⟨false, 26834343543533881⟩), (⟨false, 57872980841902⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c
      ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 61081003969078237⟩, ⟨false, 61081003969078237⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_22B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3415645719981197⟩, ⟨false, 70716239943062666⟩), (⟨false, 3496427570827451⟩, ⟨false, 69007814704266279⟩), (⟨false, 3566664182916760⟩, ⟨false, 67365022860180456⟩), (⟨false, 3627264679307613⟩, ⟨false, 65784715968327254⟩), (⟨false, 3679083235273864⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c
      ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 61081003969078237⟩, ⟨false, 61081003969078237⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_22B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2864689706114131⟩, ⟨false, 10746230700165314⟩), (⟨false, 2720099672661698⟩, ⟨false, 9653025967854169⟩), (⟨false, 2574431981210812⟩, ⟨false, 8675789566739682⟩), (⟨false, 2429738450985143⟩, ⟨false, 7801699150515526⟩), (⟨false, 2287596906501858⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c
      ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 61081003969078237⟩, ⟨false, 61081003969078237⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_22B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1369518121994569⟩, ⟨false, 2264417837898393⟩), (⟨false, 1175166619795168⟩, ⟨false, 1847892292696522⟩), (⟨false, 1005719092646426⟩, ⟨false, 1509432522651866⟩), (⟨false, 858783551133407⟩, ⟨false, 1234120945007936⟩), (⟨false, 731935291679337⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c
      ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 61081003969078237⟩, ⟨false, 61081003969078237⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_22B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 326981625360313⟩, ⟨false, 295123826533061⟩), (⟨false, 245040382901147⟩, ⟨false, 212083474774441⟩), (⟨false, 183286754078505⟩, ⟨false, 152623644229015⟩), (⟨false, 136888125407936⟩, ⟨false, 109983676500877⟩), (⟨false, 102110989233510⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c
      ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_22B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8452287073470⟩, ⟨false, 4790540354693⟩, ⟨false, 2723905892575⟩, ⟨false, 1553307941002⟩, ⟨false, 888101040901⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c
      ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_22B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 434885843⟩, ⟨false, 134741050⟩, ⟨false, 41942241⟩, ⟨false, 13110617⟩, ⟨false, 4113848⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c
      ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_22B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 16240861244⟩, ⟨false, 7391811440⟩, ⟨false, 3456178165⟩, ⟨false, 1653878183⟩, ⟨false, 806710642⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c
      ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_22B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8411878874311781⟩, ⟨false, 7930622139365073⟩, ⟨false, 7505093299574270⟩, ⟨false, 7125533167373164⟩, ⟨false, 6784838350387340⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_22B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ ⟨98760373, 100000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨19277, 20000⟩ ⟨1, 1⟩ supOwnB0_22B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 46017929109299⟩, ⟨false, 26917599947680929⟩), (⟨false, 48997835389455⟩, ⟨false, 26889798459318678⟩), (⟨false, 51966955336335⟩, ⟨false, 26862046359025857⟩), (⟨false, 54925325132765⟩, ⟨false, 26834343543533881⟩), (⟨false, 57872980841902⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3415645719981197⟩, ⟨false, 70716239943062666⟩), (⟨false, 3496427570827451⟩, ⟨false, 69007814704266279⟩), (⟨false, 3566664182916760⟩, ⟨false, 67365022860180456⟩), (⟨false, 3627264679307613⟩, ⟨false, 65784715968327254⟩), (⟨false, 3679083235273864⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2864689706114131⟩, ⟨false, 10746230700165314⟩), (⟨false, 2720099672661698⟩, ⟨false, 9653025967854169⟩), (⟨false, 2574431981210812⟩, ⟨false, 8675789566739682⟩), (⟨false, 2429738450985143⟩, ⟨false, 7801699150515526⟩), (⟨false, 2287596906501858⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1369518121994569⟩, ⟨false, 2264417837898393⟩), (⟨false, 1175166619795168⟩, ⟨false, 1847892292696522⟩), (⟨false, 1005719092646426⟩, ⟨false, 1509432522651866⟩), (⟨false, 858783551133407⟩, ⟨false, 1234120945007936⟩), (⟨false, 731935291679337⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 326981625360313⟩, ⟨false, 295123826533061⟩), (⟨false, 245040382901147⟩, ⟨false, 212083474774441⟩), (⟨false, 183286754078505⟩, ⟨false, 152623644229015⟩), (⟨false, 136888125407936⟩, ⟨false, 109983676500877⟩), (⟨false, 102110989233510⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8452287073470⟩, ⟨false, 4790540354693⟩, ⟨false, 2723905892575⟩, ⟨false, 1553307941002⟩, ⟨false, 888101040901⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 434885843⟩, ⟨false, 134741050⟩, ⟨false, 41942241⟩, ⟨false, 13110617⟩, ⟨false, 4113848⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 16240861244⟩, ⟨false, 7391811440⟩, ⟨false, 3456178165⟩, ⟨false, 1653878183⟩, ⟨false, 806710642⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8411878874311781⟩, ⟨false, 7930622139365073⟩, ⟨false, 7505093299574270⟩, ⟨false, 7125533167373164⟩, ⟨false, 6784838350387340⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_22B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ ⟨98760373, 100000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2334785640529459500⟩ ⟨19277, 20000⟩ ⟨1, 1⟩ supOwnB0_22B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_22B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 61081003969078237⟩, ⟨false, 61081003969078237⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_22B0.lowPanels) (congrArg₂ List.append supOwnB0_22B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 61081003969078237⟩, ⟨false, 61081003969078237⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_22B0.lowPanels) (congrArg₂ List.append supOwnB0_22B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 61081003969078237⟩, ⟨false, 61081003969078237⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_22B0.lowPanels) (congrArg₂ List.append supOwnB0_22B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 61081003969078237⟩, ⟨false, 61081003969078237⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_22B0.lowPanels) (congrArg₂ List.append supOwnB0_22B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 61081003969078237⟩, ⟨false, 61081003969078237⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_22B0.lowPanels) (congrArg₂ List.append supOwnB0_22B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 61081003969078237⟩, ⟨false, 61081003969078237⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_22B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_22B0.highPanels) (congrArg₂ List.append supOwnB0_22B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_22B0.highPanels) (congrArg₂ List.append supOwnB0_22B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_22B0.highPanels) (congrArg₂ List.append supOwnB0_22B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_22B0.highPanels) (congrArg₂ List.append supOwnB0_22B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ supOwnB0_22B0.c ⟨⟨false, 2334785640529459500⟩, ⟨false, 2334785640529459500⟩⟩ ⟨⟨false, 1350565191110877889⟩, ⟨false, 1350565191110877889⟩⟩ ⟨⟨false, 3236030407068178⟩, ⟨false, 3236030407068178⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_22B0.highPanels)) = [])))))))))
    supOwnB0_22B0_fin

private theorem supOwnB0_22G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨829, 800⟩ ⟨83, 80⟩ ⟨3, 1⟩ ⟨98760373, 100000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2334785640529459500⟩ supOwnB0_22G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_22G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_22B0] at hsc
  cases hsc with
  | head => exact supOwnB0_22B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_22Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_22Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_22_head supOwnB0_22_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_22G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_22G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_23_dbase :
    computeStripDBaseHi supOwnB0_23Strip.rhoLo supOwnB0_23Strip.rhoHi supOwnB0_23Strip.R
      supOwnB0_23Strip.bRhoHiHi supOwnB0_23Strip.bRhoLoHi supOwnB0_23Strip.sRhoLo = some ⟨false, 2335754496962934360⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_23Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_23G0_head :
    checkSupportHGroupHeader ⟨831, 800⟩ supOwnB0_23G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_23B0_bds :
    computeSubcellBounds ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ ⟨987194079, 1000000000⟩ ⟨false, 2335754496962934360⟩ ⟨96269, 100000⟩ ⟨1, 1⟩ supOwnB0_23B0 =
      some (⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩, ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩, ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩, ⟨⟨false, 62101414314086202⟩, ⟨false, 62101414314086202⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c
      ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 62101414314086202⟩, ⟨false, 62101414314086202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_23B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 46779761189597⟩, ⟨false, 26917599947680929⟩), (⟨false, 49809002208093⟩, ⟨false, 26889798459318678⟩), (⟨false, 52827278577050⟩, ⟨false, 26862046359025857⟩), (⟨false, 55834627077699⟩, ⟨false, 26834343543533881⟩), (⟨false, 58831084369629⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c
      ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 62101414314086202⟩, ⟨false, 62101414314086202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_23B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3463449333331376⟩, ⟨false, 70716239943062666⟩), (⟨false, 3545444527713913⟩, ⟨false, 69007814704266279⟩), (⟨false, 3616750469995440⟩, ⟨false, 67365022860180456⟩), (⟨false, 3678288003170024⟩, ⟨false, 65784715968327254⟩), (⟨false, 3730922526080242⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c
      ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 62101414314086202⟩, ⟨false, 62101414314086202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_23B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2896049642698110⟩, ⟨false, 10746230700165314⟩), (⟨false, 2749920902152445⟩, ⟨false, 9653025967854169⟩), (⟨false, 2602697739880275⟩, ⟨false, 8675789566739682⟩), (⟨false, 2456454503750724⟩, ⟨false, 7801699150515526⟩), (⟨false, 2312786475869151⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c
      ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 62101414314086202⟩, ⟨false, 62101414314086202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_23B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1381959083248598⟩, ⟨false, 2264417837898393⟩), (⟨false, 1185851199827269⟩, ⟨false, 1847892292696522⟩), (⟨false, 1014869719341352⟩, ⟨false, 1509432522651866⟩), (⟨false, 866602013217687⟩, ⟨false, 1234120945007936⟩), (⟨false, 738602193730455⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c
      ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 62101414314086202⟩, ⟨false, 62101414314086202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_23B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 329877732951392⟩, ⟨false, 295123826533061⟩), (⟨false, 247230239024367⟩, ⟨false, 212083474774441⟩), (⟨false, 184938854613955⟩, ⟨false, 152623644229015⟩), (⟨false, 138132213774433⟩, ⟨false, 109983676500877⟩), (⟨false, 103046397813949⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c
      ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_23B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8514231455912⟩, ⟨false, 4827391718117⟩, ⟨false, 2745853444080⟩, ⟨false, 1566391681115⟩, ⟨false, 895907169612⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c
      ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_23B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 460389991⟩, ⟨false, 143019892⟩, ⟨false, 44639128⟩, ⟨false, 13991718⟩, ⟨false, 4402426⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c
      ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_23B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 16904908579⟩, ⟨false, 7688904909⟩, ⟨false, 3593402857⟩, ⟨false, 1719286326⟩, ⟨false, 838808404⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c
      ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_23B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8464962494695402⟩, ⟨false, 7981878001336370⟩, ⟨false, 7554784213250921⟩, ⟨false, 7173824381668914⟩, ⟨false, 6831865246339323⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_23B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ ⟨987194079, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨96269, 100000⟩ ⟨1, 1⟩ supOwnB0_23B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 46779761189597⟩, ⟨false, 26917599947680929⟩), (⟨false, 49809002208093⟩, ⟨false, 26889798459318678⟩), (⟨false, 52827278577050⟩, ⟨false, 26862046359025857⟩), (⟨false, 55834627077699⟩, ⟨false, 26834343543533881⟩), (⟨false, 58831084369629⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3463449333331376⟩, ⟨false, 70716239943062666⟩), (⟨false, 3545444527713913⟩, ⟨false, 69007814704266279⟩), (⟨false, 3616750469995440⟩, ⟨false, 67365022860180456⟩), (⟨false, 3678288003170024⟩, ⟨false, 65784715968327254⟩), (⟨false, 3730922526080242⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2896049642698110⟩, ⟨false, 10746230700165314⟩), (⟨false, 2749920902152445⟩, ⟨false, 9653025967854169⟩), (⟨false, 2602697739880275⟩, ⟨false, 8675789566739682⟩), (⟨false, 2456454503750724⟩, ⟨false, 7801699150515526⟩), (⟨false, 2312786475869151⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1381959083248598⟩, ⟨false, 2264417837898393⟩), (⟨false, 1185851199827269⟩, ⟨false, 1847892292696522⟩), (⟨false, 1014869719341352⟩, ⟨false, 1509432522651866⟩), (⟨false, 866602013217687⟩, ⟨false, 1234120945007936⟩), (⟨false, 738602193730455⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 329877732951392⟩, ⟨false, 295123826533061⟩), (⟨false, 247230239024367⟩, ⟨false, 212083474774441⟩), (⟨false, 184938854613955⟩, ⟨false, 152623644229015⟩), (⟨false, 138132213774433⟩, ⟨false, 109983676500877⟩), (⟨false, 103046397813949⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8514231455912⟩, ⟨false, 4827391718117⟩, ⟨false, 2745853444080⟩, ⟨false, 1566391681115⟩, ⟨false, 895907169612⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 460389991⟩, ⟨false, 143019892⟩, ⟨false, 44639128⟩, ⟨false, 13991718⟩, ⟨false, 4402426⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 16904908579⟩, ⟨false, 7688904909⟩, ⟨false, 3593402857⟩, ⟨false, 1719286326⟩, ⟨false, 838808404⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8464962494695402⟩, ⟨false, 7981878001336370⟩, ⟨false, 7554784213250921⟩, ⟨false, 7173824381668914⟩, ⟨false, 6831865246339323⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_23B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ ⟨987194079, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2335754496962934360⟩ ⟨96269, 100000⟩ ⟨1, 1⟩ supOwnB0_23B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_23B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 62101414314086202⟩, ⟨false, 62101414314086202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_23B0.lowPanels) (congrArg₂ List.append supOwnB0_23B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 62101414314086202⟩, ⟨false, 62101414314086202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_23B0.lowPanels) (congrArg₂ List.append supOwnB0_23B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 62101414314086202⟩, ⟨false, 62101414314086202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_23B0.lowPanels) (congrArg₂ List.append supOwnB0_23B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 62101414314086202⟩, ⟨false, 62101414314086202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_23B0.lowPanels) (congrArg₂ List.append supOwnB0_23B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 62101414314086202⟩, ⟨false, 62101414314086202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_23B0.lowPanels) (congrArg₂ List.append supOwnB0_23B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 62101414314086202⟩, ⟨false, 62101414314086202⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_23B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_23B0.highPanels) (congrArg₂ List.append supOwnB0_23B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_23B0.highPanels) (congrArg₂ List.append supOwnB0_23B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_23B0.highPanels) (congrArg₂ List.append supOwnB0_23B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_23B0.highPanels) (congrArg₂ List.append supOwnB0_23B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ supOwnB0_23B0.c ⟨⟨false, 2335754496962934360⟩, ⟨false, 2335754496962934360⟩⟩ ⟨⟨false, 1357153313994345587⟩, ⟨false, 1357153313994345587⟩⟩ ⟨⟨false, 3345054840593774⟩, ⟨false, 3345054840593774⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_23B0.highPanels)) = [])))))))))
    supOwnB0_23B0_fin

private theorem supOwnB0_23G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨83, 80⟩ ⟨831, 800⟩ ⟨3, 1⟩ ⟨987194079, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2335754496962934360⟩ supOwnB0_23G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_23G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_23B0] at hsc
  cases hsc with
  | head => exact supOwnB0_23B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_23Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_23Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_23_head supOwnB0_23_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_23G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_23G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen.Data.Finite15To19
