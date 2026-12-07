module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N20To24Data

/-!
# Bounded-Support Prawitz Cover `20 ≤ n ≤ 24` on `[9/8, 6/5]` (`R = 3`) — Kernel Verification (Slice 00)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N20To24Sl00_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Sl00_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Sl00_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip00_dbase :
    computeStripDBaseHi supCol3N20To24Strip00.rhoLo supCol3N20To24Strip00.rhoHi supCol3N20To24Strip00.R
      supCol3N20To24Strip00.bRhoHiHi supCol3N20To24Strip00.bRhoLoHi supCol3N20To24Strip00.sRhoLo = some ⟨false, 2405086297486517062⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip00_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip00 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S00G0_head :
    checkSupportHGroupHeader ⟨1443, 1280⟩ supCol3N20To24S00G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S00G0B0_bds :
    computeSubcellBounds ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ ⟨11984201, 12500000⟩ ⟨false, 2405086297486517062⟩
      ⟨2772, 3125⟩ ⟨1, 1⟩ supCol3N20To24S00G0B0 =
      some (⟨⟨false, 2405086297486517062⟩, ⟨false, 2405086297486517062⟩⟩, ⟨⟨false, 1824086523360118612⟩, ⟨false, 1824086523360118612⟩⟩, ⟨⟨false, 11264333238159364⟩, ⟨false, 11264333238159364⟩⟩, ⟨⟨false, 113960045741179004⟩, ⟨false, 113960045741179004⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S00G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ supCol3N20To24S00G0B0.c
      ⟨⟨false, 2405086297486517062⟩, ⟨false, 2405086297486517062⟩⟩ ⟨⟨false, 1824086523360118612⟩, ⟨false, 1824086523360118612⟩⟩ ⟨⟨false, 11264333238159364⟩, ⟨false, 11264333238159364⟩⟩ ⟨⟨false, 113960045741179004⟩, ⟨false, 113960045741179004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨471, 5120⟩, [(⟨false, 3432562006942741⟩, ⟨false, 79889764751107747⟩), (⟨false, 3529976045567117⟩, ⟨false, 79083331093681325⟩), (⟨false, 3622323252205433⟩, ⟨false, 78293256040082888⟩), (⟨false, 3709818509650885⟩, ⟨false, 77519127137134089⟩), (⟨false, 3792670685883634⟩, ⟨false, 76760572121500381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S00G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ supCol3N20To24S00G0B0.c
      ⟨⟨false, 2405086297486517062⟩, ⟨false, 2405086297486517062⟩⟩ ⟨⟨false, 1824086523360118612⟩, ⟨false, 1824086523360118612⟩⟩ ⟨⟨false, 11264333238159364⟩, ⟨false, 11264333238159364⟩⟩ ⟨⟨false, 113960045741179004⟩, ⟨false, 113960045741179004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S00G0B0.lowPanels =
      [some ⟨⟨471, 5120⟩, ⟨5483, 25600⟩, [(⟨false, 7332370175203231⟩, ⟨false, 20248506196055502⟩), (⟨false, 7019752854467512⟩, ⟨false, 18821221623253182⟩), (⟨false, 6717471666086531⟩, ⟨false, 17513736820019361⟩), (⟨false, 6426247839175773⟩, ⟨false, 16314115427785785⟩), (⟨false, 6146445676707032⟩, ⟨false, 15211794648016420⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S00G0B0_low2 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ supCol3N20To24S00G0B0.c
      ⟨⟨false, 2405086297486517062⟩, ⟨false, 2405086297486517062⟩⟩ ⟨⟨false, 1824086523360118612⟩, ⟨false, 1824086523360118612⟩⟩ ⟨⟨false, 11264333238159364⟩, ⟨false, 11264333238159364⟩⟩ ⟨⟨false, 113960045741179004⟩, ⟨false, 113960045741179004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N20To24S00G0B0.lowPanels =
      [some ⟨⟨5483, 25600⟩, ⟨13, 50⟩, [(⟨false, 452829764639687⟩, ⟨false, 307732667234823⟩), (⟨false, 371859390015290⟩, ⟨false, 242751997244177⟩), (⟨false, 304969236950898⟩, ⟨false, 191633726502026⟩), (⟨false, 249834239362195⟩, ⟨false, 151390260672840⟩), (⟨false, 204475045453454⟩, ⟨false, 119684435011585⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S00G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ supCol3N20To24S00G0B0.c
      ⟨⟨false, 2405086297486517062⟩, ⟨false, 2405086297486517062⟩⟩ ⟨⟨false, 1824086523360118612⟩, ⟨false, 1824086523360118612⟩⟩ ⟨⟨false, 11264333238159364⟩, ⟨false, 11264333238159364⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S00G0B0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨5615, 8192⟩, [⟨false, 56115647174202⟩, ⟨false, 39371069883934⟩, ⟨false, 27693713087052⟩, ⟨false, 19437857589930⟩, ⟨false, 13570057797211⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S00G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ supCol3N20To24S00G0B0.c
      ⟨⟨false, 2405086297486517062⟩, ⟨false, 2405086297486517062⟩⟩ ⟨⟨false, 1824086523360118612⟩, ⟨false, 1824086523360118612⟩⟩ ⟨⟨false, 11264333238159364⟩, ⟨false, 11264333238159364⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S00G0B0.highPanels =
      [some ⟨⟨5615, 8192⟩, ⟨16001, 16384⟩, [⟨false, 5600899216752056⟩, ⟨false, 5317716169543641⟩, ⟨false, 5060076123054877⟩, ⟨false, 4824692796910934⟩, ⟨false, 4609289021991733⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S00G0B0_high2 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ supCol3N20To24S00G0B0.c
      ⟨⟨false, 2405086297486517062⟩, ⟨false, 2405086297486517062⟩⟩ ⟨⟨false, 1824086523360118612⟩, ⟨false, 1824086523360118612⟩⟩ ⟨⟨false, 11264333238159364⟩, ⟨false, 11264333238159364⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N20To24S00G0B0.highPanels =
      [some ⟨⟨16001, 16384⟩, ⟨1023, 1024⟩, [⟨false, 307188822532523⟩, ⟨false, 306828341742957⟩, ⟨false, 306468283971386⟩, ⟨false, 306108648721406⟩, ⟨false, 305749435497194⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ ⟨11984201, 12500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2772, 3125⟩ ⟨1, 1⟩ supCol3N20To24S00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨471, 5120⟩, [(⟨false, 3432562006942741⟩, ⟨false, 79889764751107747⟩), (⟨false, 3529976045567117⟩, ⟨false, 79083331093681325⟩), (⟨false, 3622323252205433⟩, ⟨false, 78293256040082888⟩), (⟨false, 3709818509650885⟩, ⟨false, 77519127137134089⟩), (⟨false, 3792670685883634⟩, ⟨false, 76760572121500381⟩)]⟩,
      some ⟨⟨471, 5120⟩, ⟨5483, 25600⟩, [(⟨false, 7332370175203231⟩, ⟨false, 20248506196055502⟩), (⟨false, 7019752854467512⟩, ⟨false, 18821221623253182⟩), (⟨false, 6717471666086531⟩, ⟨false, 17513736820019361⟩), (⟨false, 6426247839175773⟩, ⟨false, 16314115427785785⟩), (⟨false, 6146445676707032⟩, ⟨false, 15211794648016420⟩)]⟩,
      some ⟨⟨5483, 25600⟩, ⟨13, 50⟩, [(⟨false, 452829764639687⟩, ⟨false, 307732667234823⟩), (⟨false, 371859390015290⟩, ⟨false, 242751997244177⟩), (⟨false, 304969236950898⟩, ⟨false, 191633726502026⟩), (⟨false, 249834239362195⟩, ⟨false, 151390260672840⟩), (⟨false, 204475045453454⟩, ⟨false, 119684435011585⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨5615, 8192⟩, [⟨false, 56115647174202⟩, ⟨false, 39371069883934⟩, ⟨false, 27693713087052⟩, ⟨false, 19437857589930⟩, ⟨false, 13570057797211⟩]⟩,
      some ⟨⟨5615, 8192⟩, ⟨16001, 16384⟩, [⟨false, 5600899216752056⟩, ⟨false, 5317716169543641⟩, ⟨false, 5060076123054877⟩, ⟨false, 4824692796910934⟩, ⟨false, 4609289021991733⟩]⟩,
      some ⟨⟨16001, 16384⟩, ⟨1023, 1024⟩, [⟨false, 307188822532523⟩, ⟨false, 306828341742957⟩, ⟨false, 306468283971386⟩, ⟨false, 306108648721406⟩, ⟨false, 305749435497194⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S00G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ ⟨11984201, 12500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2405086297486517062⟩ ⟨2772, 3125⟩ ⟨1, 1⟩ supCol3N20To24S00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N20To24S00G0B0_bds supCol3N20To24Sl00_a0_eq supCol3N20To24Sl00_endN_eq supCol3N20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ supCol3N20To24S00G0B0.c ⟨⟨false, 2405086297486517062⟩, ⟨false, 2405086297486517062⟩⟩ ⟨⟨false, 1824086523360118612⟩, ⟨false, 1824086523360118612⟩⟩ ⟨⟨false, 11264333238159364⟩, ⟨false, 11264333238159364⟩⟩ ⟨⟨false, 113960045741179004⟩, ⟨false, 113960045741179004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S00G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S00G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ supCol3N20To24S00G0B0.c ⟨⟨false, 2405086297486517062⟩, ⟨false, 2405086297486517062⟩⟩ ⟨⟨false, 1824086523360118612⟩, ⟨false, 1824086523360118612⟩⟩ ⟨⟨false, 11264333238159364⟩, ⟨false, 11264333238159364⟩⟩ ⟨⟨false, 113960045741179004⟩, ⟨false, 113960045741179004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S00G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S00G0B0_low1 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ supCol3N20To24S00G0B0.c ⟨⟨false, 2405086297486517062⟩, ⟨false, 2405086297486517062⟩⟩ ⟨⟨false, 1824086523360118612⟩, ⟨false, 1824086523360118612⟩⟩ ⟨⟨false, 11264333238159364⟩, ⟨false, 11264333238159364⟩⟩ ⟨⟨false, 113960045741179004⟩, ⟨false, 113960045741179004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N20To24S00G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S00G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ supCol3N20To24S00G0B0.c ⟨⟨false, 2405086297486517062⟩, ⟨false, 2405086297486517062⟩⟩ ⟨⟨false, 1824086523360118612⟩, ⟨false, 1824086523360118612⟩⟩ ⟨⟨false, 11264333238159364⟩, ⟨false, 11264333238159364⟩⟩ ⟨⟨false, 113960045741179004⟩, ⟨false, 113960045741179004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N20To24S00G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ supCol3N20To24S00G0B0.c ⟨⟨false, 2405086297486517062⟩, ⟨false, 2405086297486517062⟩⟩ ⟨⟨false, 1824086523360118612⟩, ⟨false, 1824086523360118612⟩⟩ ⟨⟨false, 11264333238159364⟩, ⟨false, 11264333238159364⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S00G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ supCol3N20To24S00G0B0.c ⟨⟨false, 2405086297486517062⟩, ⟨false, 2405086297486517062⟩⟩ ⟨⟨false, 1824086523360118612⟩, ⟨false, 1824086523360118612⟩⟩ ⟨⟨false, 11264333238159364⟩, ⟨false, 11264333238159364⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S00G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S00G0B0_high1 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ supCol3N20To24S00G0B0.c ⟨⟨false, 2405086297486517062⟩, ⟨false, 2405086297486517062⟩⟩ ⟨⟨false, 1824086523360118612⟩, ⟨false, 1824086523360118612⟩⟩ ⟨⟨false, 11264333238159364⟩, ⟨false, 11264333238159364⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N20To24S00G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S00G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ supCol3N20To24S00G0B0.c ⟨⟨false, 2405086297486517062⟩, ⟨false, 2405086297486517062⟩⟩ ⟨⟨false, 1824086523360118612⟩, ⟨false, 1824086523360118612⟩⟩ ⟨⟨false, 11264333238159364⟩, ⟨false, 11264333238159364⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N20To24S00G0B0.highPanels))) = []))))))))
    supCol3N20To24S00G0B0_fin

private theorem supCol3N20To24S00G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨9, 8⟩ ⟨1443, 1280⟩ ⟨3, 1⟩ ⟨11984201, 12500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2405086297486517062⟩ supCol3N20To24S00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N20To24S00G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N20To24S00G0B0] at hsc
  cases hsc with
  | head => exact supCol3N20To24S00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N20To24Strip00_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip00 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N20To24Strip00_head supCol3N20To24Strip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N20To24S00G0] at hgrp
  cases hgrp with
  | head => exact supCol3N20To24S00G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N20To24Strip01_dbase :
    computeStripDBaseHi supCol3N20To24Strip01.rhoLo supCol3N20To24Strip01.rhoHi supCol3N20To24Strip01.R
      supCol3N20To24Strip01.bRhoHiHi supCol3N20To24Strip01.bRhoLoHi supCol3N20To24Strip01.sRhoLo = some ⟨false, 2406938063514062854⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip01_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip01 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S01G0_head :
    checkSupportHGroupHeader ⟨723, 640⟩ supCol3N20To24S01G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S01G0B0_bds :
    computeSubcellBounds ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ ⟨957998481, 1000000000⟩ ⟨false, 2406938063514062854⟩
      ⟨2213, 2500⟩ ⟨1, 1⟩ supCol3N20To24S01G0B0 =
      some (⟨⟨false, 2406938063514062854⟩, ⟨false, 2406938063514062854⟩⟩, ⟨⟨false, 1836439253766620546⟩, ⟨false, 1836439253766620546⟩⟩, ⟨⟨false, 11479023186681811⟩, ⟨false, 11479023186681811⟩⟩, ⟨⟨false, 115040917432912004⟩, ⟨false, 115040917432912004⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S01G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ supCol3N20To24S01G0B0.c
      ⟨⟨false, 2406938063514062854⟩, ⟨false, 2406938063514062854⟩⟩ ⟨⟨false, 1836439253766620546⟩, ⟨false, 1836439253766620546⟩⟩ ⟨⟨false, 11479023186681811⟩, ⟨false, 11479023186681811⟩⟩ ⟨⟨false, 115040917432912004⟩, ⟨false, 115040917432912004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S01G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5101, 51200⟩, [(⟨false, 4120869660502444⟩, ⟨false, 83396336980516609⟩), (⟨false, 4224334342690118⟩, ⟨false, 82448450447149522⟩), (⟨false, 4321237470359893⟩, ⟨false, 81522655467117168⟩), (⟨false, 4411927215665383⟩, ⟨false, 80618306822831798⟩), (⟨false, 4496700688564465⟩, ⟨false, 79734808950520958⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S01G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ supCol3N20To24S01G0B0.c
      ⟨⟨false, 2406938063514062854⟩, ⟨false, 2406938063514062854⟩⟩ ⟨⟨false, 1836439253766620546⟩, ⟨false, 1836439253766620546⟩⟩ ⟨⟨false, 11479023186681811⟩, ⟨false, 11479023186681811⟩⟩ ⟨⟨false, 115040917432912004⟩, ⟨false, 115040917432912004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S01G0B0.lowPanels =
      [some ⟨⟨5101, 51200⟩, ⟨1253, 5120⟩, [(⟨false, 7128416095546216⟩, ⟨false, 17008075776030613⟩), (⟨false, 6743988230544359⟩, ⟨false, 15668536139540032⟩), (⟨false, 6381848974334266⟩, ⟨false, 14454142400264966⟩), (⟨false, 6041023432514839⟩, ⟨false, 13350892864264057⟩), (⟨false, 5720423478376623⟩, ⟨false, 12346629528115091⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S01G0B0_low2 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ supCol3N20To24S01G0B0.c
      ⟨⟨false, 2406938063514062854⟩, ⟨false, 2406938063514062854⟩⟩ ⟨⟨false, 1836439253766620546⟩, ⟨false, 1836439253766620546⟩⟩ ⟨⟨false, 11479023186681811⟩, ⟨false, 11479023186681811⟩⟩ ⟨⟨false, 115040917432912004⟩, ⟨false, 115040917432912004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N20To24S01G0B0.lowPanels =
      [some ⟨⟨1253, 5120⟩, ⟨13, 50⟩, [(⟨false, 83634789591850⟩, ⟨false, 45563322509089⟩), (⟨false, 65661597180775⟩, ⟨false, 34330671113544⟩), (⟨false, 51456032839270⟩, ⟨false, 25873717522007⟩), (⟨false, 40258258624467⟩, ⟨false, 19505108135495⟩), (⟨false, 31452102487471⟩, ⟨false, 14708020847713⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S01G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ supCol3N20To24S01G0B0.c
      ⟨⟨false, 2406938063514062854⟩, ⟨false, 2406938063514062854⟩⟩ ⟨⟨false, 1836439253766620546⟩, ⟨false, 1836439253766620546⟩⟩ ⟨⟨false, 11479023186681811⟩, ⟨false, 11479023186681811⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S01G0B0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨5615, 8192⟩, [⟨false, 57373652291145⟩, ⟨false, 40292257059797⟩, ⟨false, 28341881024098⟩, ⟨false, 19909127905339⟩, ⟨false, 13896610360436⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S01G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ supCol3N20To24S01G0B0.c
      ⟨⟨false, 2406938063514062854⟩, ⟨false, 2406938063514062854⟩⟩ ⟨⟨false, 1836439253766620546⟩, ⟨false, 1836439253766620546⟩⟩ ⟨⟨false, 11479023186681811⟩, ⟨false, 11479023186681811⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S01G0B0.highPanels =
      [some ⟨⟨5615, 8192⟩, ⟨1023, 1024⟩, [⟨false, 6039608447207403⟩, ⟨false, 5754241424661714⟩, ⟨false, 5494710644698103⟩, ⟨false, 5257709628407246⟩, ⟨false, 5040760022366887⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S01G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ ⟨957998481, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2213, 2500⟩ ⟨1, 1⟩ supCol3N20To24S01G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5101, 51200⟩, [(⟨false, 4120869660502444⟩, ⟨false, 83396336980516609⟩), (⟨false, 4224334342690118⟩, ⟨false, 82448450447149522⟩), (⟨false, 4321237470359893⟩, ⟨false, 81522655467117168⟩), (⟨false, 4411927215665383⟩, ⟨false, 80618306822831798⟩), (⟨false, 4496700688564465⟩, ⟨false, 79734808950520958⟩)]⟩,
      some ⟨⟨5101, 51200⟩, ⟨1253, 5120⟩, [(⟨false, 7128416095546216⟩, ⟨false, 17008075776030613⟩), (⟨false, 6743988230544359⟩, ⟨false, 15668536139540032⟩), (⟨false, 6381848974334266⟩, ⟨false, 14454142400264966⟩), (⟨false, 6041023432514839⟩, ⟨false, 13350892864264057⟩), (⟨false, 5720423478376623⟩, ⟨false, 12346629528115091⟩)]⟩,
      some ⟨⟨1253, 5120⟩, ⟨13, 50⟩, [(⟨false, 83634789591850⟩, ⟨false, 45563322509089⟩), (⟨false, 65661597180775⟩, ⟨false, 34330671113544⟩), (⟨false, 51456032839270⟩, ⟨false, 25873717522007⟩), (⟨false, 40258258624467⟩, ⟨false, 19505108135495⟩), (⟨false, 31452102487471⟩, ⟨false, 14708020847713⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨5615, 8192⟩, [⟨false, 57373652291145⟩, ⟨false, 40292257059797⟩, ⟨false, 28341881024098⟩, ⟨false, 19909127905339⟩, ⟨false, 13896610360436⟩]⟩,
      some ⟨⟨5615, 8192⟩, ⟨1023, 1024⟩, [⟨false, 6039608447207403⟩, ⟨false, 5754241424661714⟩, ⟨false, 5494710644698103⟩, ⟨false, 5257709628407246⟩, ⟨false, 5040760022366887⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S01G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ ⟨957998481, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2406938063514062854⟩ ⟨2213, 2500⟩ ⟨1, 1⟩ supCol3N20To24S01G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N20To24S01G0B0_bds supCol3N20To24Sl00_a0_eq supCol3N20To24Sl00_endN_eq supCol3N20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ supCol3N20To24S01G0B0.c ⟨⟨false, 2406938063514062854⟩, ⟨false, 2406938063514062854⟩⟩ ⟨⟨false, 1836439253766620546⟩, ⟨false, 1836439253766620546⟩⟩ ⟨⟨false, 11479023186681811⟩, ⟨false, 11479023186681811⟩⟩ ⟨⟨false, 115040917432912004⟩, ⟨false, 115040917432912004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S01G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S01G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ supCol3N20To24S01G0B0.c ⟨⟨false, 2406938063514062854⟩, ⟨false, 2406938063514062854⟩⟩ ⟨⟨false, 1836439253766620546⟩, ⟨false, 1836439253766620546⟩⟩ ⟨⟨false, 11479023186681811⟩, ⟨false, 11479023186681811⟩⟩ ⟨⟨false, 115040917432912004⟩, ⟨false, 115040917432912004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S01G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S01G0B0_low1 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ supCol3N20To24S01G0B0.c ⟨⟨false, 2406938063514062854⟩, ⟨false, 2406938063514062854⟩⟩ ⟨⟨false, 1836439253766620546⟩, ⟨false, 1836439253766620546⟩⟩ ⟨⟨false, 11479023186681811⟩, ⟨false, 11479023186681811⟩⟩ ⟨⟨false, 115040917432912004⟩, ⟨false, 115040917432912004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N20To24S01G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S01G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ supCol3N20To24S01G0B0.c ⟨⟨false, 2406938063514062854⟩, ⟨false, 2406938063514062854⟩⟩ ⟨⟨false, 1836439253766620546⟩, ⟨false, 1836439253766620546⟩⟩ ⟨⟨false, 11479023186681811⟩, ⟨false, 11479023186681811⟩⟩ ⟨⟨false, 115040917432912004⟩, ⟨false, 115040917432912004⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N20To24S01G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ supCol3N20To24S01G0B0.c ⟨⟨false, 2406938063514062854⟩, ⟨false, 2406938063514062854⟩⟩ ⟨⟨false, 1836439253766620546⟩, ⟨false, 1836439253766620546⟩⟩ ⟨⟨false, 11479023186681811⟩, ⟨false, 11479023186681811⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S01G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S01G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ supCol3N20To24S01G0B0.c ⟨⟨false, 2406938063514062854⟩, ⟨false, 2406938063514062854⟩⟩ ⟨⟨false, 1836439253766620546⟩, ⟨false, 1836439253766620546⟩⟩ ⟨⟨false, 11479023186681811⟩, ⟨false, 11479023186681811⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S01G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S01G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ supCol3N20To24S01G0B0.c ⟨⟨false, 2406938063514062854⟩, ⟨false, 2406938063514062854⟩⟩ ⟨⟨false, 1836439253766620546⟩, ⟨false, 1836439253766620546⟩⟩ ⟨⟨false, 11479023186681811⟩, ⟨false, 11479023186681811⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S01G0B0.highPanels))) = []))))))
    supCol3N20To24S01G0B0_fin

private theorem supCol3N20To24S01G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨1443, 1280⟩ ⟨723, 640⟩ ⟨3, 1⟩ ⟨957998481, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2406938063514062854⟩ supCol3N20To24S01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N20To24S01G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N20To24S01G0B0] at hsc
  cases hsc with
  | head => exact supCol3N20To24S01G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N20To24Strip01_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip01 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N20To24Strip01_head supCol3N20To24Strip01_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N20To24S01G0] at hgrp
  cases hgrp with
  | head => exact supCol3N20To24S01G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N20To24Strip02_dbase :
    computeStripDBaseHi supCol3N20To24Strip02.rhoLo supCol3N20To24Strip02.rhoHi supCol3N20To24Strip02.R
      supCol3N20To24Strip02.bRhoHiHi supCol3N20To24Strip02.bRhoLoHi supCol3N20To24Strip02.sRhoLo = some ⟨false, 2410644285335024686⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip02_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip02 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S02G0_head :
    checkSupportHGroupHeader ⟨363, 320⟩ supCol3N20To24S02G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S02G0B0_bds :
    computeSubcellBounds ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ ⟨59782851, 62500000⟩ ⟨false, 2410644285335024686⟩
      ⟨44077, 50000⟩ ⟨1, 1⟩ supCol3N20To24S02G0B0 =
      some (⟨⟨false, 2410644285335024686⟩, ⟨false, 2410644285335024686⟩⟩, ⟨⟨false, 1861144714579624409⟩, ⟨false, 1861144714579624409⟩⟩, ⟨⟨false, 11909211138469667⟩, ⟨false, 11909211138469667⟩⟩, ⟨⟨false, 117176728169227654⟩, ⟨false, 117176728169227654⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S02G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ supCol3N20To24S02G0B0.c
      ⟨⟨false, 2410644285335024686⟩, ⟨false, 2410644285335024686⟩⟩ ⟨⟨false, 1861144714579624409⟩, ⟨false, 1861144714579624409⟩⟩ ⟨⟨false, 11909211138469667⟩, ⟨false, 11909211138469667⟩⟩ ⟨⟨false, 117176728169227654⟩, ⟨false, 117176728169227654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S02G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4319, 51200⟩, [(⟨false, 2892607122908597⟩, ⟨false, 75881227559322599⟩), (⟨false, 2983784636055700⟩, ⟨false, 75212233567175939⟩), (⟨false, 3071095116620321⟩, ⟨false, 74554864986990103⟩), (⟨false, 3154676174595408⟩, ⟨false, 73908872804784778⟩), (⟨false, 3234662771965369⟩, ⟨false, 73274042544244772⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S02G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ supCol3N20To24S02G0B0.c
      ⟨⟨false, 2410644285335024686⟩, ⟨false, 2410644285335024686⟩⟩ ⟨⟨false, 1861144714579624409⟩, ⟨false, 1861144714579624409⟩⟩ ⟨⟨false, 11909211138469667⟩, ⟨false, 11909211138469667⟩⟩ ⟨⟨false, 117176728169227654⟩, ⟨false, 117176728169227654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S02G0B0.lowPanels =
      [some ⟨⟨4319, 51200⟩, ⟨423, 2048⟩, [(⟨false, 7990219038580958⟩, ⟨false, 24121536124236454⟩), (⟨false, 7701441781458473⟩, ⟨false, 22580764436301633⟩), (⟨false, 7418891796074367⟩, ⟨false, 21160194799036677⟩), (⟨false, 7143727739746819⟩, ⟨false, 19848509049115092⟩), (⟨false, 6876730887726752⟩, ⟨false, 18635627167922281⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S02G0B0_low2 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ supCol3N20To24S02G0B0.c
      ⟨⟨false, 2410644285335024686⟩, ⟨false, 2410644285335024686⟩⟩ ⟨⟨false, 1861144714579624409⟩, ⟨false, 1861144714579624409⟩⟩ ⟨⟨false, 11909211138469667⟩, ⟨false, 11909211138469667⟩⟩ ⟨⟨false, 117176728169227654⟩, ⟨false, 117176728169227654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N20To24S02G0B0.lowPanels =
      [some ⟨⟨423, 2048⟩, ⟨13, 50⟩, [(⟨false, 617418265796323⟩, ⟨false, 441117187064306⟩), (⟨false, 512368860606769⟩, ⟨false, 352101759024872⟩), (⟨false, 424716296686564⟩, ⟨false, 281282043212288⟩), (⟨false, 351766666235286⟩, ⟨false, 224888770630087⟩), (⟨false, 291170036177182⟩, ⟨false, 179944173040159⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S02G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ supCol3N20To24S02G0B0.c
      ⟨⟨false, 2410644285335024686⟩, ⟨false, 2410644285335024686⟩⟩ ⟨⟨false, 1861144714579624409⟩, ⟨false, 1861144714579624409⟩⟩ ⟨⟨false, 11909211138469667⟩, ⟨false, 11909211138469667⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S02G0B0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨41, 64⟩, [⟨false, 50327990553399⟩, ⟨false, 35200934550210⟩, ⟨false, 24714428342106⟩, ⟨false, 17398024792739⟩, ⟨false, 12273594635130⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S02G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ supCol3N20To24S02G0B0.c
      ⟨⟨false, 2410644285335024686⟩, ⟨false, 2410644285335024686⟩⟩ ⟨⟨false, 1861144714579624409⟩, ⟨false, 1861144714579624409⟩⟩ ⟨⟨false, 11909211138469667⟩, ⟨false, 11909211138469667⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S02G0B0.highPanels =
      [some ⟨⟨41, 64⟩, ⟨15267, 16384⟩, [⟨false, 3963692422286232⟩, ⟨false, 3695258365424911⟩, ⟨false, 3452656407661822⟩, ⟨false, 3232509090138968⟩, ⟨false, 3032033887172077⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S02G0B0_high2 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ supCol3N20To24S02G0B0.c
      ⟨⟨false, 2410644285335024686⟩, ⟨false, 2410644285335024686⟩⟩ ⟨⟨false, 1861144714579624409⟩, ⟨false, 1861144714579624409⟩⟩ ⟨⟨false, 11909211138469667⟩, ⟨false, 11909211138469667⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N20To24S02G0B0.highPanels =
      [some ⟨⟨15267, 16384⟩, ⟨1023, 1024⟩, [⟨false, 2169828715361873⟩, ⟨false, 2147828756119646⟩, ⟨false, 2126134679432718⟩, ⟨false, 2104741697964847⟩, ⟨false, 2083645104087596⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S02G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ ⟨59782851, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨44077, 50000⟩ ⟨1, 1⟩ supCol3N20To24S02G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4319, 51200⟩, [(⟨false, 2892607122908597⟩, ⟨false, 75881227559322599⟩), (⟨false, 2983784636055700⟩, ⟨false, 75212233567175939⟩), (⟨false, 3071095116620321⟩, ⟨false, 74554864986990103⟩), (⟨false, 3154676174595408⟩, ⟨false, 73908872804784778⟩), (⟨false, 3234662771965369⟩, ⟨false, 73274042544244772⟩)]⟩,
      some ⟨⟨4319, 51200⟩, ⟨423, 2048⟩, [(⟨false, 7990219038580958⟩, ⟨false, 24121536124236454⟩), (⟨false, 7701441781458473⟩, ⟨false, 22580764436301633⟩), (⟨false, 7418891796074367⟩, ⟨false, 21160194799036677⟩), (⟨false, 7143727739746819⟩, ⟨false, 19848509049115092⟩), (⟨false, 6876730887726752⟩, ⟨false, 18635627167922281⟩)]⟩,
      some ⟨⟨423, 2048⟩, ⟨13, 50⟩, [(⟨false, 617418265796323⟩, ⟨false, 441117187064306⟩), (⟨false, 512368860606769⟩, ⟨false, 352101759024872⟩), (⟨false, 424716296686564⟩, ⟨false, 281282043212288⟩), (⟨false, 351766666235286⟩, ⟨false, 224888770630087⟩), (⟨false, 291170036177182⟩, ⟨false, 179944173040159⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨41, 64⟩, [⟨false, 50327990553399⟩, ⟨false, 35200934550210⟩, ⟨false, 24714428342106⟩, ⟨false, 17398024792739⟩, ⟨false, 12273594635130⟩]⟩,
      some ⟨⟨41, 64⟩, ⟨15267, 16384⟩, [⟨false, 3963692422286232⟩, ⟨false, 3695258365424911⟩, ⟨false, 3452656407661822⟩, ⟨false, 3232509090138968⟩, ⟨false, 3032033887172077⟩]⟩,
      some ⟨⟨15267, 16384⟩, ⟨1023, 1024⟩, [⟨false, 2169828715361873⟩, ⟨false, 2147828756119646⟩, ⟨false, 2126134679432718⟩, ⟨false, 2104741697964847⟩, ⟨false, 2083645104087596⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S02G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ ⟨59782851, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2410644285335024686⟩ ⟨44077, 50000⟩ ⟨1, 1⟩ supCol3N20To24S02G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N20To24S02G0B0_bds supCol3N20To24Sl00_a0_eq supCol3N20To24Sl00_endN_eq supCol3N20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ supCol3N20To24S02G0B0.c ⟨⟨false, 2410644285335024686⟩, ⟨false, 2410644285335024686⟩⟩ ⟨⟨false, 1861144714579624409⟩, ⟨false, 1861144714579624409⟩⟩ ⟨⟨false, 11909211138469667⟩, ⟨false, 11909211138469667⟩⟩ ⟨⟨false, 117176728169227654⟩, ⟨false, 117176728169227654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S02G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ supCol3N20To24S02G0B0.c ⟨⟨false, 2410644285335024686⟩, ⟨false, 2410644285335024686⟩⟩ ⟨⟨false, 1861144714579624409⟩, ⟨false, 1861144714579624409⟩⟩ ⟨⟨false, 11909211138469667⟩, ⟨false, 11909211138469667⟩⟩ ⟨⟨false, 117176728169227654⟩, ⟨false, 117176728169227654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S02G0B0_low1 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ supCol3N20To24S02G0B0.c ⟨⟨false, 2410644285335024686⟩, ⟨false, 2410644285335024686⟩⟩ ⟨⟨false, 1861144714579624409⟩, ⟨false, 1861144714579624409⟩⟩ ⟨⟨false, 11909211138469667⟩, ⟨false, 11909211138469667⟩⟩ ⟨⟨false, 117176728169227654⟩, ⟨false, 117176728169227654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N20To24S02G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S02G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ supCol3N20To24S02G0B0.c ⟨⟨false, 2410644285335024686⟩, ⟨false, 2410644285335024686⟩⟩ ⟨⟨false, 1861144714579624409⟩, ⟨false, 1861144714579624409⟩⟩ ⟨⟨false, 11909211138469667⟩, ⟨false, 11909211138469667⟩⟩ ⟨⟨false, 117176728169227654⟩, ⟨false, 117176728169227654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N20To24S02G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ supCol3N20To24S02G0B0.c ⟨⟨false, 2410644285335024686⟩, ⟨false, 2410644285335024686⟩⟩ ⟨⟨false, 1861144714579624409⟩, ⟨false, 1861144714579624409⟩⟩ ⟨⟨false, 11909211138469667⟩, ⟨false, 11909211138469667⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S02G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S02G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ supCol3N20To24S02G0B0.c ⟨⟨false, 2410644285335024686⟩, ⟨false, 2410644285335024686⟩⟩ ⟨⟨false, 1861144714579624409⟩, ⟨false, 1861144714579624409⟩⟩ ⟨⟨false, 11909211138469667⟩, ⟨false, 11909211138469667⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S02G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S02G0B0_high1 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ supCol3N20To24S02G0B0.c ⟨⟨false, 2410644285335024686⟩, ⟨false, 2410644285335024686⟩⟩ ⟨⟨false, 1861144714579624409⟩, ⟨false, 1861144714579624409⟩⟩ ⟨⟨false, 11909211138469667⟩, ⟨false, 11909211138469667⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N20To24S02G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S02G0B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ supCol3N20To24S02G0B0.c ⟨⟨false, 2410644285335024686⟩, ⟨false, 2410644285335024686⟩⟩ ⟨⟨false, 1861144714579624409⟩, ⟨false, 1861144714579624409⟩⟩ ⟨⟨false, 11909211138469667⟩, ⟨false, 11909211138469667⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N20To24S02G0B0.highPanels))) = []))))))))
    supCol3N20To24S02G0B0_fin

private theorem supCol3N20To24S02G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨723, 640⟩ ⟨363, 320⟩ ⟨3, 1⟩ ⟨59782851, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2410644285335024686⟩ supCol3N20To24S02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N20To24S02G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N20To24S02G0B0] at hsc
  cases hsc with
  | head => exact supCol3N20To24S02G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N20To24Strip02_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip02 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N20To24Strip02_head supCol3N20To24Strip02_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N20To24S02G0] at hgrp
  cases hgrp with
  | head => exact supCol3N20To24S02G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N20To24Strip03_dbase :
    computeStripDBaseHi supCol3N20To24Strip03.rhoLo supCol3N20To24Strip03.rhoHi supCol3N20To24Strip03.R
      supCol3N20To24Strip03.bRhoHiHi supCol3N20To24Strip03.bRhoLoHi supCol3N20To24Strip03.sRhoLo = some ⟨false, 2414354086977258321⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip03_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip03 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S03G0_head :
    checkSupportHGroupHeader ⟨729, 640⟩ supCol3N20To24S03G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S03G0B0_bds :
    computeSubcellBounds ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ ⟨59690991, 62500000⟩ ⟨false, 2414354086977258321⟩
      ⟨87791, 100000⟩ ⟨1, 1⟩ supCol3N20To24S03G0B0 =
      some (⟨⟨false, 2414354086977258321⟩, ⟨false, 2414354086977258321⟩⟩, ⟨⟨false, 1885850175392628272⟩, ⟨false, 1885850175392628272⟩⟩, ⟨⟨false, 12340477576672895⟩, ⟨false, 12340477576672895⟩⟩, ⟨⟨false, 119279511967750652⟩, ⟨false, 119279511967750652⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S03G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ supCol3N20To24S03G0B0.c
      ⟨⟨false, 2414354086977258321⟩, ⟨false, 2414354086977258321⟩⟩ ⟨⟨false, 1885850175392628272⟩, ⟨false, 1885850175392628272⟩⟩ ⟨⟨false, 12340477576672895⟩, ⟨false, 12340477576672895⟩⟩ ⟨⟨false, 119279511967750652⟩, ⟨false, 119279511967750652⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S03G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5101, 51200⟩, [(⟨false, 4193489785191021⟩, ⟨false, 83715980326124163⟩), (⟨false, 4300338482137672⟩, ⟨false, 82776286707108727⟩), (⟨false, 4400563095621574⟩, ⟨false, 81858179817657565⟩), (⟨false, 4494499154580263⟩, ⟨false, 80961038846545229⟩), (⟨false, 4582455187665270⟩, ⟨false, 80084261861813757⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S03G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ supCol3N20To24S03G0B0.c
      ⟨⟨false, 2414354086977258321⟩, ⟨false, 2414354086977258321⟩⟩ ⟨⟨false, 1885850175392628272⟩, ⟨false, 1885850175392628272⟩⟩ ⟨⟨false, 12340477576672895⟩, ⟨false, 12340477576672895⟩⟩ ⟨⟨false, 119279511967750652⟩, ⟨false, 119279511967750652⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S03G0B0.lowPanels =
      [some ⟨⟨5101, 51200⟩, ⟨2937, 12800⟩, [(⟨false, 7251743226067244⟩, ⟨false, 17383382448038135⟩), (⟨false, 6888285413692301⟩, ⟨false, 16042174399493731⟩), (⟨false, 6541974987584045⟩, ⟨false, 14822513830465421⟩), (⟨false, 6212777410089040⟩, ⟨false, 13711409005762732⟩), (⟨false, 5900369163491188⟩, ⟨false, 12697474484076410⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S03G0B0_low2 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ supCol3N20To24S03G0B0.c
      ⟨⟨false, 2414354086977258321⟩, ⟨false, 2414354086977258321⟩⟩ ⟨⟨false, 1885850175392628272⟩, ⟨false, 1885850175392628272⟩⟩ ⟨⟨false, 12340477576672895⟩, ⟨false, 12340477576672895⟩⟩ ⟨⟨false, 119279511967750652⟩, ⟨false, 119279511967750652⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N20To24S03G0B0.lowPanels =
      [some ⟨⟨2937, 12800⟩, ⟨13, 50⟩, [(⟨false, 248555299891987⟩, ⟨false, 148220978923501⟩), (⟨false, 200408510939040⟩, ⟨false, 114660090520756⟩), (⟨false, 161322076704071⟩, ⟨false, 88738357731127⟩), (⟨false, 129672099347485⟩, ⟨false, 68708163268892⟩), (⟨false, 104100704317733⟩, ⟨false, 53223623536640⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S03G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ supCol3N20To24S03G0B0.c
      ⟨⟨false, 2414354086977258321⟩, ⟨false, 2414354086977258321⟩⟩ ⟨⟨false, 1885850175392628272⟩, ⟨false, 1885850175392628272⟩⟩ ⟨⟨false, 12340477576672895⟩, ⟨false, 12340477576672895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S03G0B0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨165, 256⟩, [⟨false, 67121195038609⟩, ⟨false, 47532100689315⟩, ⟨false, 33753974894557⟩, ⟨false, 24032600315843⟩, ⟨false, 16942076178145⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S03G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ supCol3N20To24S03G0B0.c
      ⟨⟨false, 2414354086977258321⟩, ⟨false, 2414354086977258321⟩⟩ ⟨⟨false, 1885850175392628272⟩, ⟨false, 1885850175392628272⟩⟩ ⟨⟨false, 12340477576672895⟩, ⟨false, 12340477576672895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S03G0B0.highPanels =
      [some ⟨⟨165, 256⟩, ⟨1023, 1024⟩, [⟨false, 5597984002760629⟩, ⟨false, 5320916783720881⟩, ⟨false, 5069273488036032⟩, ⟨false, 4839749723163277⟩, ⟨false, 4630138372847615⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S03G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ ⟨59690991, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨87791, 100000⟩ ⟨1, 1⟩ supCol3N20To24S03G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5101, 51200⟩, [(⟨false, 4193489785191021⟩, ⟨false, 83715980326124163⟩), (⟨false, 4300338482137672⟩, ⟨false, 82776286707108727⟩), (⟨false, 4400563095621574⟩, ⟨false, 81858179817657565⟩), (⟨false, 4494499154580263⟩, ⟨false, 80961038846545229⟩), (⟨false, 4582455187665270⟩, ⟨false, 80084261861813757⟩)]⟩,
      some ⟨⟨5101, 51200⟩, ⟨2937, 12800⟩, [(⟨false, 7251743226067244⟩, ⟨false, 17383382448038135⟩), (⟨false, 6888285413692301⟩, ⟨false, 16042174399493731⟩), (⟨false, 6541974987584045⟩, ⟨false, 14822513830465421⟩), (⟨false, 6212777410089040⟩, ⟨false, 13711409005762732⟩), (⟨false, 5900369163491188⟩, ⟨false, 12697474484076410⟩)]⟩,
      some ⟨⟨2937, 12800⟩, ⟨13, 50⟩, [(⟨false, 248555299891987⟩, ⟨false, 148220978923501⟩), (⟨false, 200408510939040⟩, ⟨false, 114660090520756⟩), (⟨false, 161322076704071⟩, ⟨false, 88738357731127⟩), (⟨false, 129672099347485⟩, ⟨false, 68708163268892⟩), (⟨false, 104100704317733⟩, ⟨false, 53223623536640⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨165, 256⟩, [⟨false, 67121195038609⟩, ⟨false, 47532100689315⟩, ⟨false, 33753974894557⟩, ⟨false, 24032600315843⟩, ⟨false, 16942076178145⟩]⟩,
      some ⟨⟨165, 256⟩, ⟨1023, 1024⟩, [⟨false, 5597984002760629⟩, ⟨false, 5320916783720881⟩, ⟨false, 5069273488036032⟩, ⟨false, 4839749723163277⟩, ⟨false, 4630138372847615⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S03G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ ⟨59690991, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2414354086977258321⟩ ⟨87791, 100000⟩ ⟨1, 1⟩ supCol3N20To24S03G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N20To24S03G0B0_bds supCol3N20To24Sl00_a0_eq supCol3N20To24Sl00_endN_eq supCol3N20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ supCol3N20To24S03G0B0.c ⟨⟨false, 2414354086977258321⟩, ⟨false, 2414354086977258321⟩⟩ ⟨⟨false, 1885850175392628272⟩, ⟨false, 1885850175392628272⟩⟩ ⟨⟨false, 12340477576672895⟩, ⟨false, 12340477576672895⟩⟩ ⟨⟨false, 119279511967750652⟩, ⟨false, 119279511967750652⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S03G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S03G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ supCol3N20To24S03G0B0.c ⟨⟨false, 2414354086977258321⟩, ⟨false, 2414354086977258321⟩⟩ ⟨⟨false, 1885850175392628272⟩, ⟨false, 1885850175392628272⟩⟩ ⟨⟨false, 12340477576672895⟩, ⟨false, 12340477576672895⟩⟩ ⟨⟨false, 119279511967750652⟩, ⟨false, 119279511967750652⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S03G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S03G0B0_low1 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ supCol3N20To24S03G0B0.c ⟨⟨false, 2414354086977258321⟩, ⟨false, 2414354086977258321⟩⟩ ⟨⟨false, 1885850175392628272⟩, ⟨false, 1885850175392628272⟩⟩ ⟨⟨false, 12340477576672895⟩, ⟨false, 12340477576672895⟩⟩ ⟨⟨false, 119279511967750652⟩, ⟨false, 119279511967750652⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N20To24S03G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S03G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ supCol3N20To24S03G0B0.c ⟨⟨false, 2414354086977258321⟩, ⟨false, 2414354086977258321⟩⟩ ⟨⟨false, 1885850175392628272⟩, ⟨false, 1885850175392628272⟩⟩ ⟨⟨false, 12340477576672895⟩, ⟨false, 12340477576672895⟩⟩ ⟨⟨false, 119279511967750652⟩, ⟨false, 119279511967750652⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N20To24S03G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ supCol3N20To24S03G0B0.c ⟨⟨false, 2414354086977258321⟩, ⟨false, 2414354086977258321⟩⟩ ⟨⟨false, 1885850175392628272⟩, ⟨false, 1885850175392628272⟩⟩ ⟨⟨false, 12340477576672895⟩, ⟨false, 12340477576672895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S03G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S03G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ supCol3N20To24S03G0B0.c ⟨⟨false, 2414354086977258321⟩, ⟨false, 2414354086977258321⟩⟩ ⟨⟨false, 1885850175392628272⟩, ⟨false, 1885850175392628272⟩⟩ ⟨⟨false, 12340477576672895⟩, ⟨false, 12340477576672895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S03G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S03G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ supCol3N20To24S03G0B0.c ⟨⟨false, 2414354086977258321⟩, ⟨false, 2414354086977258321⟩⟩ ⟨⟨false, 1885850175392628272⟩, ⟨false, 1885850175392628272⟩⟩ ⟨⟨false, 12340477576672895⟩, ⟨false, 12340477576672895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S03G0B0.highPanels))) = []))))))
    supCol3N20To24S03G0B0_fin

private theorem supCol3N20To24S03G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨363, 320⟩ ⟨729, 640⟩ ⟨3, 1⟩ ⟨59690991, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2414354086977258321⟩ supCol3N20To24S03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N20To24S03G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N20To24S03G0B0] at hsc
  cases hsc with
  | head => exact supCol3N20To24S03G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N20To24Strip03_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip03 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N20To24Strip03_head supCol3N20To24Strip03_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N20To24S03G0] at hgrp
  cases hgrp with
  | head => exact supCol3N20To24S03G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N20To24Strip04_dbase :
    computeStripDBaseHi supCol3N20To24Strip04.rhoLo supCol3N20To24Strip04.rhoHi supCol3N20To24Strip04.R
      supCol3N20To24Strip04.bRhoHiHi supCol3N20To24Strip04.bRhoLoHi supCol3N20To24Strip04.sRhoLo = some ⟨false, 2418067462676156238⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip04_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip04 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S04G0_head :
    checkSupportHGroupHeader ⟨183, 160⟩ supCol3N20To24S04G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S04G0B0_bds :
    computeSubcellBounds ⟨729, 640⟩ ⟨183, 160⟩ ⟨3, 1⟩ ⟨238397299, 250000000⟩ ⟨false, 2418067462676156238⟩
      ⟨87431, 100000⟩ ⟨1, 1⟩ supCol3N20To24S04G0B0 =
      some (⟨⟨false, 2418067462676156238⟩, ⟨false, 2418067462676156238⟩⟩, ⟨⟨false, 1910555636205632135⟩, ⟨false, 1910555636205632135⟩⟩, ⟨⟨false, 12772823683597150⟩, ⟨false, 12772823683597150⟩⟩, ⟨⟨false, 121350991340700616⟩, ⟨false, 121350991340700616⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S04G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨729, 640⟩ ⟨183, 160⟩ ⟨3, 1⟩ supCol3N20To24S04G0B0.c
      ⟨⟨false, 2418067462676156238⟩, ⟨false, 2418067462676156238⟩⟩ ⟨⟨false, 1910555636205632135⟩, ⟨false, 1910555636205632135⟩⟩ ⟨⟨false, 12772823683597150⟩, ⟨false, 12772823683597150⟩⟩ ⟨⟨false, 121350991340700616⟩, ⟨false, 121350991340700616⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S04G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5101, 51200⟩, [(⟨false, 4264236751902054⟩, ⟨false, 83715980326124163⟩), (⟨false, 4372902527453908⟩, ⟨false, 82776286707108727⟩), (⟨false, 4474833383488370⟩, ⟨false, 81858179817657565⟩), (⟨false, 4570370264486917⟩, ⟨false, 80961038846545229⟩), (⟨false, 4659826615730048⟩, ⟨false, 80084261861813757⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S04G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨729, 640⟩ ⟨183, 160⟩ ⟨3, 1⟩ supCol3N20To24S04G0B0.c
      ⟨⟨false, 2418067462676156238⟩, ⟨false, 2418067462676156238⟩⟩ ⟨⟨false, 1910555636205632135⟩, ⟨false, 1910555636205632135⟩⟩ ⟨⟨false, 12772823683597150⟩, ⟨false, 12772823683597150⟩⟩ ⟨⟨false, 121350991340700616⟩, ⟨false, 121350991340700616⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S04G0B0.lowPanels =
      [some ⟨⟨5101, 51200⟩, ⟨13, 50⟩, [(⟨false, 7728688739504057⟩, ⟨false, 17551611726330040⟩), (⟨false, 7307648883554174⟩, ⟨false, 16177446674895216⟩), (⟨false, 6912884645328159⟩, ⟨false, 14932362916353681⟩), (⟨false, 6542769979640478⟩, ⟨false, 13801627929467187⟩), (⟨false, 6195680883612554⟩, ⟨false, 12772517273915948⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S04G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨729, 640⟩ ⟨183, 160⟩ ⟨3, 1⟩ supCol3N20To24S04G0B0.c
      ⟨⟨false, 2418067462676156238⟩, ⟨false, 2418067462676156238⟩⟩ ⟨⟨false, 1910555636205632135⟩, ⟨false, 1910555636205632135⟩⟩ ⟨⟨false, 12772823683597150⟩, ⟨false, 12772823683597150⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S04G0B0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨5629, 8192⟩, [⟨false, 74941427060176⟩, ⟨false, 52944588151251⟩, ⟨false, 37504285885043⟩, ⟨false, 26623835119804⟩, ⟨false, 18759584570177⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S04G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨729, 640⟩ ⟨183, 160⟩ ⟨3, 1⟩ supCol3N20To24S04G0B0.c
      ⟨⟨false, 2418067462676156238⟩, ⟨false, 2418067462676156238⟩⟩ ⟨⟨false, 1910555636205632135⟩, ⟨false, 1910555636205632135⟩⟩ ⟨⟨false, 12772823683597150⟩, ⟨false, 12772823683597150⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S04G0B0.highPanels =
      [some ⟨⟨5629, 8192⟩, ⟨1023, 1024⟩, [⟨false, 5755393426154196⟩, ⟨false, 5474425640763410⟩, ⟨false, 5219098189802771⟩, ⟨false, 4986113435980647⟩, ⟨false, 4773158502538373⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S04G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨729, 640⟩ ⟨183, 160⟩ ⟨3, 1⟩ ⟨238397299, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨87431, 100000⟩ ⟨1, 1⟩ supCol3N20To24S04G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5101, 51200⟩, [(⟨false, 4264236751902054⟩, ⟨false, 83715980326124163⟩), (⟨false, 4372902527453908⟩, ⟨false, 82776286707108727⟩), (⟨false, 4474833383488370⟩, ⟨false, 81858179817657565⟩), (⟨false, 4570370264486917⟩, ⟨false, 80961038846545229⟩), (⟨false, 4659826615730048⟩, ⟨false, 80084261861813757⟩)]⟩,
      some ⟨⟨5101, 51200⟩, ⟨13, 50⟩, [(⟨false, 7728688739504057⟩, ⟨false, 17551611726330040⟩), (⟨false, 7307648883554174⟩, ⟨false, 16177446674895216⟩), (⟨false, 6912884645328159⟩, ⟨false, 14932362916353681⟩), (⟨false, 6542769979640478⟩, ⟨false, 13801627929467187⟩), (⟨false, 6195680883612554⟩, ⟨false, 12772517273915948⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨5629, 8192⟩, [⟨false, 74941427060176⟩, ⟨false, 52944588151251⟩, ⟨false, 37504285885043⟩, ⟨false, 26623835119804⟩, ⟨false, 18759584570177⟩]⟩,
      some ⟨⟨5629, 8192⟩, ⟨1023, 1024⟩, [⟨false, 5755393426154196⟩, ⟨false, 5474425640763410⟩, ⟨false, 5219098189802771⟩, ⟨false, 4986113435980647⟩, ⟨false, 4773158502538373⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S04G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨729, 640⟩ ⟨183, 160⟩ ⟨3, 1⟩ ⟨238397299, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2418067462676156238⟩ ⟨87431, 100000⟩ ⟨1, 1⟩ supCol3N20To24S04G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N20To24S04G0B0_bds supCol3N20To24Sl00_a0_eq supCol3N20To24Sl00_endN_eq supCol3N20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨729, 640⟩ ⟨183, 160⟩ ⟨3, 1⟩ supCol3N20To24S04G0B0.c ⟨⟨false, 2418067462676156238⟩, ⟨false, 2418067462676156238⟩⟩ ⟨⟨false, 1910555636205632135⟩, ⟨false, 1910555636205632135⟩⟩ ⟨⟨false, 12772823683597150⟩, ⟨false, 12772823683597150⟩⟩ ⟨⟨false, 121350991340700616⟩, ⟨false, 121350991340700616⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S04G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S04G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨729, 640⟩ ⟨183, 160⟩ ⟨3, 1⟩ supCol3N20To24S04G0B0.c ⟨⟨false, 2418067462676156238⟩, ⟨false, 2418067462676156238⟩⟩ ⟨⟨false, 1910555636205632135⟩, ⟨false, 1910555636205632135⟩⟩ ⟨⟨false, 12772823683597150⟩, ⟨false, 12772823683597150⟩⟩ ⟨⟨false, 121350991340700616⟩, ⟨false, 121350991340700616⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S04G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S04G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨729, 640⟩ ⟨183, 160⟩ ⟨3, 1⟩ supCol3N20To24S04G0B0.c ⟨⟨false, 2418067462676156238⟩, ⟨false, 2418067462676156238⟩⟩ ⟨⟨false, 1910555636205632135⟩, ⟨false, 1910555636205632135⟩⟩ ⟨⟨false, 12772823683597150⟩, ⟨false, 12772823683597150⟩⟩ ⟨⟨false, 121350991340700616⟩, ⟨false, 121350991340700616⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S04G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨729, 640⟩ ⟨183, 160⟩ ⟨3, 1⟩ supCol3N20To24S04G0B0.c ⟨⟨false, 2418067462676156238⟩, ⟨false, 2418067462676156238⟩⟩ ⟨⟨false, 1910555636205632135⟩, ⟨false, 1910555636205632135⟩⟩ ⟨⟨false, 12772823683597150⟩, ⟨false, 12772823683597150⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S04G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S04G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨729, 640⟩ ⟨183, 160⟩ ⟨3, 1⟩ supCol3N20To24S04G0B0.c ⟨⟨false, 2418067462676156238⟩, ⟨false, 2418067462676156238⟩⟩ ⟨⟨false, 1910555636205632135⟩, ⟨false, 1910555636205632135⟩⟩ ⟨⟨false, 12772823683597150⟩, ⟨false, 12772823683597150⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S04G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S04G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨729, 640⟩ ⟨183, 160⟩ ⟨3, 1⟩ supCol3N20To24S04G0B0.c ⟨⟨false, 2418067462676156238⟩, ⟨false, 2418067462676156238⟩⟩ ⟨⟨false, 1910555636205632135⟩, ⟨false, 1910555636205632135⟩⟩ ⟨⟨false, 12772823683597150⟩, ⟨false, 12772823683597150⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S04G0B0.highPanels))) = []))))))
    supCol3N20To24S04G0B0_fin

private theorem supCol3N20To24S04G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨729, 640⟩ ⟨183, 160⟩ ⟨3, 1⟩ ⟨238397299, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2418067462676156238⟩ supCol3N20To24S04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N20To24S04G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N20To24S04G0B0] at hsc
  cases hsc with
  | head => exact supCol3N20To24S04G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N20To24Strip04_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip04 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N20To24Strip04_head supCol3N20To24Strip04_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N20To24S04G0] at hgrp
  cases hgrp with
  | head => exact supCol3N20To24S04G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N20To24Strip05_dbase :
    computeStripDBaseHi supCol3N20To24Strip05.rhoLo supCol3N20To24Strip05.rhoHi supCol3N20To24Strip05.R
      supCol3N20To24Strip05.bRhoHiHi supCol3N20To24Strip05.bRhoLoHi supCol3N20To24Strip05.sRhoLo = some ⟨false, 2421784407820032418⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip05_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip05 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S05G0_head :
    checkSupportHGroupHeader ⟨147, 128⟩ supCol3N20To24S05G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S05G0B0_bds :
    computeSubcellBounds ⟨183, 160⟩ ⟨147, 128⟩ ⟨3, 1⟩ ⟨14876963, 15625000⟩ ⟨false, 2421784407820032418⟩
      ⟨43537, 50000⟩ ⟨1, 1⟩ supCol3N20To24S05G0B0 =
      some (⟨⟨false, 2421784407820032418⟩, ⟨false, 2421784407820032418⟩⟩, ⟨⟨false, 1935261097018635998⟩, ⟨false, 1935261097018635998⟩⟩, ⟨⟨false, 13206250576835895⟩, ⟨false, 13206250576835895⟩⟩, ⟨⟨false, 123392748106445384⟩, ⟨false, 123392748106445384⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S05G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨183, 160⟩ ⟨147, 128⟩ ⟨3, 1⟩ supCol3N20To24S05G0B0.c
      ⟨⟨false, 2421784407820032418⟩, ⟨false, 2421784407820032418⟩⟩ ⟨⟨false, 1935261097018635998⟩, ⟨false, 1935261097018635998⟩⟩ ⟨⟨false, 13206250576835895⟩, ⟨false, 13206250576835895⟩⟩ ⟨⟨false, 123392748106445384⟩, ⟨false, 123392748106445384⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S05G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3919, 25600⟩, [(⟨false, 9094634704738917⟩, ⟨false, 97545932536421057⟩), (⟨false, 9110703139298019⟩, ⟨false, 95732824435341411⟩), (⟨false, 9113261146806338⟩, ⟨false, 94000113324742279⟩), (⟨false, 9104074293209887⟩, ⟨false, 92343006611164330⟩), (⟨false, 9084711739468464⟩, ⟨false, 90757041797530920⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S05G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨183, 160⟩ ⟨147, 128⟩ ⟨3, 1⟩ supCol3N20To24S05G0B0.c
      ⟨⟨false, 2421784407820032418⟩, ⟨false, 2421784407820032418⟩⟩ ⟨⟨false, 1935261097018635998⟩, ⟨false, 1935261097018635998⟩⟩ ⟨⟨false, 13206250576835895⟩, ⟨false, 13206250576835895⟩⟩ ⟨⟨false, 123392748106445384⟩, ⟨false, 123392748106445384⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S05G0B0.lowPanels =
      [some ⟨⟨3919, 25600⟩, ⟨13, 50⟩, [(⟨false, 3201446299656483⟩, ⟨false, 3747464992914075⟩), (⟨false, 2873351192067257⟩, ⟨false, 3248844090178174⟩), (⟨false, 2578448435635076⟩, ⟨false, 2820524696429014⟩), (⟨false, 2313663310511540⟩, ⟨false, 2451940393035274⟩), (⟨false, 2076102414452869⟩, ⟨false, 2134222896588861⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S05G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨183, 160⟩ ⟨147, 128⟩ ⟨3, 1⟩ supCol3N20To24S05G0B0.c
      ⟨⟨false, 2421784407820032418⟩, ⟨false, 2421784407820032418⟩⟩ ⟨⟨false, 1935261097018635998⟩, ⟨false, 1935261097018635998⟩⟩ ⟨⟨false, 13206250576835895⟩, ⟨false, 13206250576835895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S05G0B0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨5629, 8192⟩, [⟨false, 80141001992013⟩, ⟨false, 56695084213191⟩, ⟨false, 40207566819418⟩, ⟨false, 28574338956066⟩, ⟨false, 20190526918289⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S05G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨183, 160⟩ ⟨147, 128⟩ ⟨3, 1⟩ supCol3N20To24S05G0B0.c
      ⟨⟨false, 2421784407820032418⟩, ⟨false, 2421784407820032418⟩⟩ ⟨⟨false, 1935261097018635998⟩, ⟨false, 1935261097018635998⟩⟩ ⟨⟨false, 13206250576835895⟩, ⟨false, 13206250576835895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S05G0B0.highPanels =
      [some ⟨⟨5629, 8192⟩, ⟨1023, 1024⟩, [⟨false, 5915207761106623⟩, ⟨false, 5630070316618424⟩, ⟨false, 5370869815555266⟩, ⟨false, 5134278029339542⟩, ⟨false, 4917731880818488⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S05G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨183, 160⟩ ⟨147, 128⟩ ⟨3, 1⟩ ⟨14876963, 15625000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨43537, 50000⟩ ⟨1, 1⟩ supCol3N20To24S05G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨3919, 25600⟩, [(⟨false, 9094634704738917⟩, ⟨false, 97545932536421057⟩), (⟨false, 9110703139298019⟩, ⟨false, 95732824435341411⟩), (⟨false, 9113261146806338⟩, ⟨false, 94000113324742279⟩), (⟨false, 9104074293209887⟩, ⟨false, 92343006611164330⟩), (⟨false, 9084711739468464⟩, ⟨false, 90757041797530920⟩)]⟩,
      some ⟨⟨3919, 25600⟩, ⟨13, 50⟩, [(⟨false, 3201446299656483⟩, ⟨false, 3747464992914075⟩), (⟨false, 2873351192067257⟩, ⟨false, 3248844090178174⟩), (⟨false, 2578448435635076⟩, ⟨false, 2820524696429014⟩), (⟨false, 2313663310511540⟩, ⟨false, 2451940393035274⟩), (⟨false, 2076102414452869⟩, ⟨false, 2134222896588861⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨5629, 8192⟩, [⟨false, 80141001992013⟩, ⟨false, 56695084213191⟩, ⟨false, 40207566819418⟩, ⟨false, 28574338956066⟩, ⟨false, 20190526918289⟩]⟩,
      some ⟨⟨5629, 8192⟩, ⟨1023, 1024⟩, [⟨false, 5915207761106623⟩, ⟨false, 5630070316618424⟩, ⟨false, 5370869815555266⟩, ⟨false, 5134278029339542⟩, ⟨false, 4917731880818488⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S05G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨183, 160⟩ ⟨147, 128⟩ ⟨3, 1⟩ ⟨14876963, 15625000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2421784407820032418⟩ ⟨43537, 50000⟩ ⟨1, 1⟩ supCol3N20To24S05G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N20To24S05G0B0_bds supCol3N20To24Sl00_a0_eq supCol3N20To24Sl00_endN_eq supCol3N20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨183, 160⟩ ⟨147, 128⟩ ⟨3, 1⟩ supCol3N20To24S05G0B0.c ⟨⟨false, 2421784407820032418⟩, ⟨false, 2421784407820032418⟩⟩ ⟨⟨false, 1935261097018635998⟩, ⟨false, 1935261097018635998⟩⟩ ⟨⟨false, 13206250576835895⟩, ⟨false, 13206250576835895⟩⟩ ⟨⟨false, 123392748106445384⟩, ⟨false, 123392748106445384⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S05G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S05G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨183, 160⟩ ⟨147, 128⟩ ⟨3, 1⟩ supCol3N20To24S05G0B0.c ⟨⟨false, 2421784407820032418⟩, ⟨false, 2421784407820032418⟩⟩ ⟨⟨false, 1935261097018635998⟩, ⟨false, 1935261097018635998⟩⟩ ⟨⟨false, 13206250576835895⟩, ⟨false, 13206250576835895⟩⟩ ⟨⟨false, 123392748106445384⟩, ⟨false, 123392748106445384⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S05G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S05G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨183, 160⟩ ⟨147, 128⟩ ⟨3, 1⟩ supCol3N20To24S05G0B0.c ⟨⟨false, 2421784407820032418⟩, ⟨false, 2421784407820032418⟩⟩ ⟨⟨false, 1935261097018635998⟩, ⟨false, 1935261097018635998⟩⟩ ⟨⟨false, 13206250576835895⟩, ⟨false, 13206250576835895⟩⟩ ⟨⟨false, 123392748106445384⟩, ⟨false, 123392748106445384⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S05G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨183, 160⟩ ⟨147, 128⟩ ⟨3, 1⟩ supCol3N20To24S05G0B0.c ⟨⟨false, 2421784407820032418⟩, ⟨false, 2421784407820032418⟩⟩ ⟨⟨false, 1935261097018635998⟩, ⟨false, 1935261097018635998⟩⟩ ⟨⟨false, 13206250576835895⟩, ⟨false, 13206250576835895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S05G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S05G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨183, 160⟩ ⟨147, 128⟩ ⟨3, 1⟩ supCol3N20To24S05G0B0.c ⟨⟨false, 2421784407820032418⟩, ⟨false, 2421784407820032418⟩⟩ ⟨⟨false, 1935261097018635998⟩, ⟨false, 1935261097018635998⟩⟩ ⟨⟨false, 13206250576835895⟩, ⟨false, 13206250576835895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S05G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S05G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨183, 160⟩ ⟨147, 128⟩ ⟨3, 1⟩ supCol3N20To24S05G0B0.c ⟨⟨false, 2421784407820032418⟩, ⟨false, 2421784407820032418⟩⟩ ⟨⟨false, 1935261097018635998⟩, ⟨false, 1935261097018635998⟩⟩ ⟨⟨false, 13206250576835895⟩, ⟨false, 13206250576835895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S05G0B0.highPanels))) = []))))))
    supCol3N20To24S05G0B0_fin

private theorem supCol3N20To24S05G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨183, 160⟩ ⟨147, 128⟩ ⟨3, 1⟩ ⟨14876963, 15625000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2421784407820032418⟩ supCol3N20To24S05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N20To24S05G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N20To24S05G0B0] at hsc
  cases hsc with
  | head => exact supCol3N20To24S05G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N20To24Strip05_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip05 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N20To24Strip05_head supCol3N20To24Strip05_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N20To24S05G0] at hgrp
  cases hgrp with
  | head => exact supCol3N20To24S05G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N20To24Strip06_dbase :
    computeStripDBaseHi supCol3N20To24Strip06.rhoLo supCol3N20To24Strip06.rhoHi supCol3N20To24Strip06.R
      supCol3N20To24Strip06.bRhoHiHi supCol3N20To24Strip06.bRhoLoHi supCol3N20To24Strip06.sRhoLo = some ⟨false, 2425504914338436329⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip06_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip06 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S06G0_head :
    checkSupportHGroupHeader ⟨369, 320⟩ supCol3N20To24S06G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S06G0B0_bds :
    computeSubcellBounds ⟨147, 128⟩ ⟨369, 320⟩ ⟨3, 1⟩ ⟨950665157, 1000000000⟩ ⟨false, 2425504914338436329⟩
      ⟨542, 625⟩ ⟨1, 1⟩ supCol3N20To24S06G0B0 =
      some (⟨⟨false, 2425504914338436329⟩, ⟨false, 2425504914338436329⟩⟩, ⟨⟨false, 1959966557831639865⟩, ⟨false, 1959966557831639865⟩⟩, ⟨⟨false, 13640759553313000⟩, ⟨false, 13640759553313000⟩⟩, ⟨⟨false, 125406239989028640⟩, ⟨false, 125406239989028640⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S06G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨147, 128⟩ ⟨369, 320⟩ ⟨3, 1⟩ supCol3N20To24S06G0B0.c
      ⟨⟨false, 2425504914338436329⟩, ⟨false, 2425504914338436329⟩⟩ ⟨⟨false, 1959966557831639865⟩, ⟨false, 1959966557831639865⟩⟩ ⟨⟨false, 13640759553313000⟩, ⟨false, 13640759553313000⟩⟩ ⟨⟨false, 125406239989028640⟩, ⟨false, 125406239989028640⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S06G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨431, 2560⟩, [(⟨false, 10264672370974396⟩, ⟨false, 99090721918587741⟩), (⟨false, 10220133351824462⟩, ⟨false, 97112808421901831⟩), (⟨false, 10164013806749867⟩, ⟨false, 95232959143815880⟩), (⟨false, 10098389302551452⟩, ⟨false, 93444774100348157⟩), (⟨false, 10025049093204101⟩, ⟨false, 91742464496564325⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S06G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨147, 128⟩ ⟨369, 320⟩ ⟨3, 1⟩ supCol3N20To24S06G0B0.c
      ⟨⟨false, 2425504914338436329⟩, ⟨false, 2425504914338436329⟩⟩ ⟨⟨false, 1959966557831639865⟩, ⟨false, 1959966557831639865⟩⟩ ⟨⟨false, 13640759553313000⟩, ⟨false, 13640759553313000⟩⟩ ⟨⟨false, 125406239989028640⟩, ⟨false, 125406239989028640⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S06G0B0.lowPanels =
      [some ⟨⟨431, 2560⟩, ⟨13, 50⟩, [(⟨false, 2257391352655569⟩, ⟨false, 2208919062575437⟩), (⟨false, 1987473907482417⟩, ⟨false, 1874894664921227⟩), (⟨false, 1749094721247459⟩, ⟨false, 1593467317752008⟩), (⟨false, 1538858926105732⟩, ⟨false, 1355983089793993⟩), (⟨false, 1353641332527179⟩, ⟨false, 1155278918547259⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S06G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨147, 128⟩ ⟨369, 320⟩ ⟨3, 1⟩ supCol3N20To24S06G0B0.c
      ⟨⟨false, 2425504914338436329⟩, ⟨false, 2425504914338436329⟩⟩ ⟨⟨false, 1959966557831639865⟩, ⟨false, 1959966557831639865⟩⟩ ⟨⟨false, 13640759553313000⟩, ⟨false, 13640759553313000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S06G0B0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨5615, 8192⟩, [⟨false, 83520132391478⟩, ⟨false, 59351511267242⟩, ⟨false, 42269628080047⟩, ⟨false, 30157859773697⟩, ⟨false, 21427733337977⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S06G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨147, 128⟩ ⟨369, 320⟩ ⟨3, 1⟩ supCol3N20To24S06G0B0.c
      ⟨⟨false, 2425504914338436329⟩, ⟨false, 2425504914338436329⟩⟩ ⟨⟨false, 1959966557831639865⟩, ⟨false, 1959966557831639865⟩⟩ ⟨⟨false, 13640759553313000⟩, ⟨false, 13640759553313000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S06G0B0.highPanels =
      [some ⟨⟨5615, 8192⟩, ⟨1023, 1024⟩, [⟨false, 6170995708090093⟩, ⟨false, 5881309296598139⟩, ⟨false, 5618255687623569⟩, ⟨false, 5379021289077054⟩, ⟨false, 5160012085373664⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S06G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨147, 128⟩ ⟨369, 320⟩ ⟨3, 1⟩ ⟨950665157, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨542, 625⟩ ⟨1, 1⟩ supCol3N20To24S06G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨431, 2560⟩, [(⟨false, 10264672370974396⟩, ⟨false, 99090721918587741⟩), (⟨false, 10220133351824462⟩, ⟨false, 97112808421901831⟩), (⟨false, 10164013806749867⟩, ⟨false, 95232959143815880⟩), (⟨false, 10098389302551452⟩, ⟨false, 93444774100348157⟩), (⟨false, 10025049093204101⟩, ⟨false, 91742464496564325⟩)]⟩,
      some ⟨⟨431, 2560⟩, ⟨13, 50⟩, [(⟨false, 2257391352655569⟩, ⟨false, 2208919062575437⟩), (⟨false, 1987473907482417⟩, ⟨false, 1874894664921227⟩), (⟨false, 1749094721247459⟩, ⟨false, 1593467317752008⟩), (⟨false, 1538858926105732⟩, ⟨false, 1355983089793993⟩), (⟨false, 1353641332527179⟩, ⟨false, 1155278918547259⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨5615, 8192⟩, [⟨false, 83520132391478⟩, ⟨false, 59351511267242⟩, ⟨false, 42269628080047⟩, ⟨false, 30157859773697⟩, ⟨false, 21427733337977⟩]⟩,
      some ⟨⟨5615, 8192⟩, ⟨1023, 1024⟩, [⟨false, 6170995708090093⟩, ⟨false, 5881309296598139⟩, ⟨false, 5618255687623569⟩, ⟨false, 5379021289077054⟩, ⟨false, 5160012085373664⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S06G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨147, 128⟩ ⟨369, 320⟩ ⟨3, 1⟩ ⟨950665157, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2425504914338436329⟩ ⟨542, 625⟩ ⟨1, 1⟩ supCol3N20To24S06G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N20To24S06G0B0_bds supCol3N20To24Sl00_a0_eq supCol3N20To24Sl00_endN_eq supCol3N20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨147, 128⟩ ⟨369, 320⟩ ⟨3, 1⟩ supCol3N20To24S06G0B0.c ⟨⟨false, 2425504914338436329⟩, ⟨false, 2425504914338436329⟩⟩ ⟨⟨false, 1959966557831639865⟩, ⟨false, 1959966557831639865⟩⟩ ⟨⟨false, 13640759553313000⟩, ⟨false, 13640759553313000⟩⟩ ⟨⟨false, 125406239989028640⟩, ⟨false, 125406239989028640⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S06G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S06G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨147, 128⟩ ⟨369, 320⟩ ⟨3, 1⟩ supCol3N20To24S06G0B0.c ⟨⟨false, 2425504914338436329⟩, ⟨false, 2425504914338436329⟩⟩ ⟨⟨false, 1959966557831639865⟩, ⟨false, 1959966557831639865⟩⟩ ⟨⟨false, 13640759553313000⟩, ⟨false, 13640759553313000⟩⟩ ⟨⟨false, 125406239989028640⟩, ⟨false, 125406239989028640⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S06G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S06G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨147, 128⟩ ⟨369, 320⟩ ⟨3, 1⟩ supCol3N20To24S06G0B0.c ⟨⟨false, 2425504914338436329⟩, ⟨false, 2425504914338436329⟩⟩ ⟨⟨false, 1959966557831639865⟩, ⟨false, 1959966557831639865⟩⟩ ⟨⟨false, 13640759553313000⟩, ⟨false, 13640759553313000⟩⟩ ⟨⟨false, 125406239989028640⟩, ⟨false, 125406239989028640⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S06G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨147, 128⟩ ⟨369, 320⟩ ⟨3, 1⟩ supCol3N20To24S06G0B0.c ⟨⟨false, 2425504914338436329⟩, ⟨false, 2425504914338436329⟩⟩ ⟨⟨false, 1959966557831639865⟩, ⟨false, 1959966557831639865⟩⟩ ⟨⟨false, 13640759553313000⟩, ⟨false, 13640759553313000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S06G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S06G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨147, 128⟩ ⟨369, 320⟩ ⟨3, 1⟩ supCol3N20To24S06G0B0.c ⟨⟨false, 2425504914338436329⟩, ⟨false, 2425504914338436329⟩⟩ ⟨⟨false, 1959966557831639865⟩, ⟨false, 1959966557831639865⟩⟩ ⟨⟨false, 13640759553313000⟩, ⟨false, 13640759553313000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S06G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S06G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨147, 128⟩ ⟨369, 320⟩ ⟨3, 1⟩ supCol3N20To24S06G0B0.c ⟨⟨false, 2425504914338436329⟩, ⟨false, 2425504914338436329⟩⟩ ⟨⟨false, 1959966557831639865⟩, ⟨false, 1959966557831639865⟩⟩ ⟨⟨false, 13640759553313000⟩, ⟨false, 13640759553313000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S06G0B0.highPanels))) = []))))))
    supCol3N20To24S06G0B0_fin

private theorem supCol3N20To24S06G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨147, 128⟩ ⟨369, 320⟩ ⟨3, 1⟩ ⟨950665157, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2425504914338436329⟩ supCol3N20To24S06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N20To24S06G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N20To24S06G0B0] at hsc
  cases hsc with
  | head => exact supCol3N20To24S06G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N20To24Strip06_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip06 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N20To24Strip06_head supCol3N20To24Strip06_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N20To24S06G0] at hgrp
  cases hgrp with
  | head => exact supCol3N20To24S06G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N20To24Strip07_dbase :
    computeStripDBaseHi supCol3N20To24Strip07.rhoLo supCol3N20To24Strip07.rhoHi supCol3N20To24Strip07.R
      supCol3N20To24Strip07.bRhoHiHi supCol3N20To24Strip07.bRhoLoHi supCol3N20To24Strip07.sRhoLo = some ⟨false, 2429228976466760446⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip07_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip07 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S07G0_head :
    checkSupportHGroupHeader ⟨741, 640⟩ supCol3N20To24S07G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S07G0B0_bds :
    computeSubcellBounds ⟨369, 320⟩ ⟨741, 640⟩ ⟨3, 1⟩ ⟨474603883, 500000000⟩ ⟨false, 2429228976466760446⟩
      ⟨86369, 100000⟩ ⟨1, 1⟩ supCol3N20To24S07G0B0 =
      some (⟨⟨false, 2429228976466760446⟩, ⟨false, 2429228976466760446⟩⟩, ⟨⟨false, 1984672018644643728⟩, ⟨false, 1984672018644643728⟩⟩, ⟨⟨false, 14076351783900999⟩, ⟨false, 14076351783900999⟩⟩, ⟨⟨false, 127392812505535077⟩, ⟨false, 127392812505535077⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S07G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨369, 320⟩ ⟨741, 640⟩ ⟨3, 1⟩ supCol3N20To24S07G0B0.c
      ⟨⟨false, 2429228976466760446⟩, ⟨false, 2429228976466760446⟩⟩ ⟨⟨false, 1984672018644643728⟩, ⟨false, 1984672018644643728⟩⟩ ⟨⟨false, 14076351783900999⟩, ⟨false, 14076351783900999⟩⟩ ⟨⟨false, 127392812505535077⟩, ⟨false, 127392812505535077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S07G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4701, 25600⟩, [(⟨false, 11260479530540595⟩, ⟨false, 100066536926856511⟩), (⟨false, 11151908379935646⟩, ⟨false, 97966729906732285⟩), (⟨false, 11035793477808376⟩, ⟨false, 95980525818650308⟩), (⟨false, 10914251452336656⟩, ⟨false, 94099534133568604⟩), (⟨false, 10789038392709817⟩, ⟨false, 92316230915631681⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S07G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨369, 320⟩ ⟨741, 640⟩ ⟨3, 1⟩ supCol3N20To24S07G0B0.c
      ⟨⟨false, 2429228976466760446⟩, ⟨false, 2429228976466760446⟩⟩ ⟨⟨false, 1984672018644643728⟩, ⟨false, 1984672018644643728⟩⟩ ⟨⟨false, 14076351783900999⟩, ⟨false, 14076351783900999⟩⟩ ⟨⟨false, 127392812505535077⟩, ⟨false, 127392812505535077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S07G0B0.lowPanels =
      [some ⟨⟨4701, 25600⟩, ⟨13, 50⟩, [(⟨false, 1557559686447464⟩, ⟨false, 1256083831088673⟩), (⟨false, 1346285712750137⟩, ⟨false, 1043169992908198⟩), (⟨false, 1162793973086476⟩, ⟨false, 867341856890594⟩), (⟨false, 1003694598876558⟩, ⟨false, 721946679023254⟩), (⟨false, 865931330294009⟩, ⟨false, 601562914150106⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S07G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨369, 320⟩ ⟨741, 640⟩ ⟨3, 1⟩ supCol3N20To24S07G0B0.c
      ⟨⟨false, 2429228976466760446⟩, ⟨false, 2429228976466760446⟩⟩ ⟨⟨false, 1984672018644643728⟩, ⟨false, 1984672018644643728⟩⟩ ⟨⟨false, 14076351783900999⟩, ⟨false, 14076351783900999⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S07G0B0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨5615, 8192⟩, [⟨false, 90959534975786⟩, ⟨false, 64847118051116⟩, ⟨false, 46323887550277⟩, ⟨false, 33149823870425⟩, ⟨false, 23661947005473⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S07G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨369, 320⟩ ⟨741, 640⟩ ⟨3, 1⟩ supCol3N20To24S07G0B0.c
      ⟨⟨false, 2429228976466760446⟩, ⟨false, 2429228976466760446⟩⟩ ⟨⟨false, 1984672018644643728⟩, ⟨false, 1984672018644643728⟩⟩ ⟨⟨false, 14076351783900999⟩, ⟨false, 14076351783900999⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S07G0B0.highPanels =
      [some ⟨⟨5615, 8192⟩, ⟨1023, 1024⟩, [⟨false, 6336846354129508⟩, ⟨false, 6043018478878352⟩, ⟨false, 5775956091377437⟩, ⟨false, 5533000080205016⟩, ⟨false, 5310352805748072⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S07G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨369, 320⟩ ⟨741, 640⟩ ⟨3, 1⟩ ⟨474603883, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨86369, 100000⟩ ⟨1, 1⟩ supCol3N20To24S07G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4701, 25600⟩, [(⟨false, 11260479530540595⟩, ⟨false, 100066536926856511⟩), (⟨false, 11151908379935646⟩, ⟨false, 97966729906732285⟩), (⟨false, 11035793477808376⟩, ⟨false, 95980525818650308⟩), (⟨false, 10914251452336656⟩, ⟨false, 94099534133568604⟩), (⟨false, 10789038392709817⟩, ⟨false, 92316230915631681⟩)]⟩,
      some ⟨⟨4701, 25600⟩, ⟨13, 50⟩, [(⟨false, 1557559686447464⟩, ⟨false, 1256083831088673⟩), (⟨false, 1346285712750137⟩, ⟨false, 1043169992908198⟩), (⟨false, 1162793973086476⟩, ⟨false, 867341856890594⟩), (⟨false, 1003694598876558⟩, ⟨false, 721946679023254⟩), (⟨false, 865931330294009⟩, ⟨false, 601562914150106⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨5615, 8192⟩, [⟨false, 90959534975786⟩, ⟨false, 64847118051116⟩, ⟨false, 46323887550277⟩, ⟨false, 33149823870425⟩, ⟨false, 23661947005473⟩]⟩,
      some ⟨⟨5615, 8192⟩, ⟨1023, 1024⟩, [⟨false, 6336846354129508⟩, ⟨false, 6043018478878352⟩, ⟨false, 5775956091377437⟩, ⟨false, 5533000080205016⟩, ⟨false, 5310352805748072⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S07G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨369, 320⟩ ⟨741, 640⟩ ⟨3, 1⟩ ⟨474603883, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2429228976466760446⟩ ⟨86369, 100000⟩ ⟨1, 1⟩ supCol3N20To24S07G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N20To24S07G0B0_bds supCol3N20To24Sl00_a0_eq supCol3N20To24Sl00_endN_eq supCol3N20To24Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨369, 320⟩ ⟨741, 640⟩ ⟨3, 1⟩ supCol3N20To24S07G0B0.c ⟨⟨false, 2429228976466760446⟩, ⟨false, 2429228976466760446⟩⟩ ⟨⟨false, 1984672018644643728⟩, ⟨false, 1984672018644643728⟩⟩ ⟨⟨false, 14076351783900999⟩, ⟨false, 14076351783900999⟩⟩ ⟨⟨false, 127392812505535077⟩, ⟨false, 127392812505535077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S07G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S07G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨369, 320⟩ ⟨741, 640⟩ ⟨3, 1⟩ supCol3N20To24S07G0B0.c ⟨⟨false, 2429228976466760446⟩, ⟨false, 2429228976466760446⟩⟩ ⟨⟨false, 1984672018644643728⟩, ⟨false, 1984672018644643728⟩⟩ ⟨⟨false, 14076351783900999⟩, ⟨false, 14076351783900999⟩⟩ ⟨⟨false, 127392812505535077⟩, ⟨false, 127392812505535077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S07G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S07G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨369, 320⟩ ⟨741, 640⟩ ⟨3, 1⟩ supCol3N20To24S07G0B0.c ⟨⟨false, 2429228976466760446⟩, ⟨false, 2429228976466760446⟩⟩ ⟨⟨false, 1984672018644643728⟩, ⟨false, 1984672018644643728⟩⟩ ⟨⟨false, 14076351783900999⟩, ⟨false, 14076351783900999⟩⟩ ⟨⟨false, 127392812505535077⟩, ⟨false, 127392812505535077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S07G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨369, 320⟩ ⟨741, 640⟩ ⟨3, 1⟩ supCol3N20To24S07G0B0.c ⟨⟨false, 2429228976466760446⟩, ⟨false, 2429228976466760446⟩⟩ ⟨⟨false, 1984672018644643728⟩, ⟨false, 1984672018644643728⟩⟩ ⟨⟨false, 14076351783900999⟩, ⟨false, 14076351783900999⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S07G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S07G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨369, 320⟩ ⟨741, 640⟩ ⟨3, 1⟩ supCol3N20To24S07G0B0.c ⟨⟨false, 2429228976466760446⟩, ⟨false, 2429228976466760446⟩⟩ ⟨⟨false, 1984672018644643728⟩, ⟨false, 1984672018644643728⟩⟩ ⟨⟨false, 14076351783900999⟩, ⟨false, 14076351783900999⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S07G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S07G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨369, 320⟩ ⟨741, 640⟩ ⟨3, 1⟩ supCol3N20To24S07G0B0.c ⟨⟨false, 2429228976466760446⟩, ⟨false, 2429228976466760446⟩⟩ ⟨⟨false, 1984672018644643728⟩, ⟨false, 1984672018644643728⟩⟩ ⟨⟨false, 14076351783900999⟩, ⟨false, 14076351783900999⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S07G0B0.highPanels))) = []))))))
    supCol3N20To24S07G0B0_fin

private theorem supCol3N20To24S07G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨369, 320⟩ ⟨741, 640⟩ ⟨3, 1⟩ ⟨474603883, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2429228976466760446⟩ supCol3N20To24S07G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N20To24S07G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N20To24S07G0B0] at hsc
  cases hsc with
  | head => exact supCol3N20To24S07G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N20To24Strip07_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip07 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N20To24Strip07_head supCol3N20To24Strip07_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N20To24S07G0] at hgrp
  cases hgrp with
  | head => exact supCol3N20To24S07G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
