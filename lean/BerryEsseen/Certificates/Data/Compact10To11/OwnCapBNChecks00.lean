module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.Compact10To11.OwnCapBNData

@[expose] public section

namespace BerryEsseen

private theorem ownCap1011BNSl00_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNSl00_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNSl00_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNStrip00_dbase :
    computeStripDBaseHi ownCap1011BNStrip00.rhoLo ownCap1011BNStrip00.rhoHi ownCap1011BNStrip00.R
      ownCap1011BNStrip00.bRhoHiHi ownCap1011BNStrip00.bRhoLoHi ownCap1011BNStrip00.sRhoLo = some ⟨false, 2385512900694339239⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNStrip00_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip00 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS00G0_head :
    checkSupportHGroupHeader ⟨441, 400⟩ ownCap1011BNS00G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS00G0B0_bds :
    computeSubcellBounds ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ⟨966602615539, 1000000000000⟩ ⟨false, 2385512900694339239⟩
      ⟨400, 441⟩ ⟨1, 1⟩ ownCap1011BNS00G0B0 =
      some (⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩, ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩, ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩, ⟨⟨false, 101893165215899110⟩, ⟨false, 101893165215899110⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS00G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c
      ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 101893165215899110⟩, ⟨false, 101893165215899110⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1334120140953503⟩, ⟨false, 77631508774368352⟩), (⟨false, 1445597028483669⟩, ⟨false, 76976775156472648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS00G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c
      ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 101893165215899110⟩, ⟨false, 101893165215899110⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS00G0B0.lowPanels =
      [some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 4595058735143119⟩, ⟨false, 39463208763690123⟩), (⟨false, 4747304025453094⟩, ⟨false, 37378153498258048⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS00G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c
      ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 101893165215899110⟩, ⟨false, 101893165215899110⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS00G0B0.lowPanels =
      [some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 5452119464060263⟩, ⟨false, 15524380445416551⟩), (⟨false, 5163345437818339⟩, ⟨false, 13527949024780253⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS00G0B0_low3 :
    evalSupportLowChunk16 [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c
      ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 101893165215899110⟩, ⟨false, 101893165215899110⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS00G0B0.lowPanels =
      [some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3158218732696690⟩, ⟨false, 4074733707458930⟩), (⟨false, 2620233812677225⟩, ⟨false, 3141357062681736⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS00G0B0_low4 :
    evalSupportLowChunk16 [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c
      ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 101893165215899110⟩, ⟨false, 101893165215899110⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS00G0B0.lowPanels =
      [some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 496860783014631⟩, ⟨false, 380486260604246⟩), (⟨false, 363535984607126⟩, ⟨false, 259007478546125⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS00G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c
      ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS00G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 289615415693479⟩, ⟨false, 167921617269464⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS00G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c
      ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS00G0B0.highPanels =
      [some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 16720408514791⟩, ⟨false, 8361053792340⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS00G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c
      ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS00G0B0.highPanels =
      [some ⟨⟨6651, 10240⟩, ⟨507981, 655360⟩, [⟨false, 894165844710892⟩, ⟨false, 639542292194178⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS00G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c
      ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS00G0B0.highPanels =
      [some ⟨⟨507981, 655360⟩, ⟨536613, 655360⟩, [⟨false, 1441348864023203⟩, ⟨false, 1186486078035521⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS00G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c
      ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS00G0B0.highPanels =
      [some ⟨⟨536613, 655360⟩, ⟨113049, 131072⟩, [⟨false, 2450356891156095⟩, ⟨false, 2177644383322205⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS00G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c
      ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011BNS00G0B0.highPanels =
      [some ⟨⟨113049, 131072⟩, ⟨593877, 655360⟩, [⟨false, 3126209401475954⟩, ⟨false, 2938343768550365⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS00G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c
      ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011BNS00G0B0.highPanels =
      [some ⟨⟨593877, 655360⟩, ⟨622509, 655360⟩, [⟨false, 2826061587544528⟩, ⟨false, 2756752413367711⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS00G0B0_high7 :
    evalSupportHighChunk16 [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c
      ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 ownCap1011BNS00G0B0.highPanels =
      [some ⟨⟨622509, 655360⟩, ⟨1023, 1024⟩, [⟨false, 1372705586202835⟩, ⟨false, 1365388523637801⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ⟨966602615539, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨400, 441⟩ ⟨1, 1⟩ ownCap1011BNS00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1334120140953503⟩, ⟨false, 77631508774368352⟩), (⟨false, 1445597028483669⟩, ⟨false, 76976775156472648⟩)]⟩,
      some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 4595058735143119⟩, ⟨false, 39463208763690123⟩), (⟨false, 4747304025453094⟩, ⟨false, 37378153498258048⟩)]⟩,
      some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 5452119464060263⟩, ⟨false, 15524380445416551⟩), (⟨false, 5163345437818339⟩, ⟨false, 13527949024780253⟩)]⟩,
      some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3158218732696690⟩, ⟨false, 4074733707458930⟩), (⟨false, 2620233812677225⟩, ⟨false, 3141357062681736⟩)]⟩,
      some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 496860783014631⟩, ⟨false, 380486260604246⟩), (⟨false, 363535984607126⟩, ⟨false, 259007478546125⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 289615415693479⟩, ⟨false, 167921617269464⟩]⟩,
      some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 16720408514791⟩, ⟨false, 8361053792340⟩]⟩,
      some ⟨⟨6651, 10240⟩, ⟨507981, 655360⟩, [⟨false, 894165844710892⟩, ⟨false, 639542292194178⟩]⟩,
      some ⟨⟨507981, 655360⟩, ⟨536613, 655360⟩, [⟨false, 1441348864023203⟩, ⟨false, 1186486078035521⟩]⟩,
      some ⟨⟨536613, 655360⟩, ⟨113049, 131072⟩, [⟨false, 2450356891156095⟩, ⟨false, 2177644383322205⟩]⟩,
      some ⟨⟨113049, 131072⟩, ⟨593877, 655360⟩, [⟨false, 3126209401475954⟩, ⟨false, 2938343768550365⟩]⟩,
      some ⟨⟨593877, 655360⟩, ⟨622509, 655360⟩, [⟨false, 2826061587544528⟩, ⟨false, 2756752413367711⟩]⟩,
      some ⟨⟨622509, 655360⟩, ⟨1023, 1024⟩, [⟨false, 1372705586202835⟩, ⟨false, 1365388523637801⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS00G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ⟨966602615539, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2385512900694339239⟩ ⟨400, 441⟩ ⟨1, 1⟩ ownCap1011BNS00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011BNS00G0B0_bds ownCap1011BNSl00_a0_eq ownCap1011BNSl00_endN_eq ownCap1011BNSl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 101893165215899110⟩, ⟨false, 101893165215899110⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS00G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS00G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 101893165215899110⟩, ⟨false, 101893165215899110⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS00G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS00G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 101893165215899110⟩, ⟨false, 101893165215899110⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS00G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS00G0B0_low2 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 101893165215899110⟩, ⟨false, 101893165215899110⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS00G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS00G0B0_low3 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 101893165215899110⟩, ⟨false, 101893165215899110⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS00G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS00G0B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 101893165215899110⟩, ⟨false, 101893165215899110⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 (ownCap1011BNS00G0B0.lowPanels))) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS00G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS00G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS00G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS00G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS00G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS00G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS00G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS00G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS00G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011BNS00G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS00G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011BNS00G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS00G0B0_high6 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 (ownCap1011BNS00G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS00G0B0_high7 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ownCap1011BNS00G0B0.c ⟨⟨false, 2385512900694339239⟩, ⟨false, 2385512900694339239⟩⟩ ⟨⟨false, 1623989329023623871⟩, ⟨false, 1623989329023623871⟩⟩ ⟨⟨false, 9005137883393813⟩, ⟨false, 9005137883393813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 8 (ownCap1011BNS00G0B0.highPanels))) = [])))))))))))))))))
    ownCap1011BNS00G0B0_fin

private theorem ownCap1011BNS00G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨11, 10⟩ ⟨441, 400⟩ ⟨12, 5⟩ ⟨966602615539, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2385512900694339239⟩ ownCap1011BNS00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011BNS00G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011BNS00G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011BNS00G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011BNStrip00_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip00 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011BNStrip00_head ownCap1011BNStrip00_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011BNS00G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011BNS00G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011BNStrip01_dbase :
    computeStripDBaseHi ownCap1011BNStrip01.rhoLo ownCap1011BNStrip01.rhoHi ownCap1011BNStrip01.R
      ownCap1011BNStrip01.bRhoHiHi ownCap1011BNStrip01.bRhoLoHi ownCap1011BNStrip01.sRhoLo = some ⟨false, 2387477961582260015⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNStrip01_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip01 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS01G0_head :
    checkSupportHGroupHeader ⟨221, 200⟩ ownCap1011BNS01G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS01G0B0_bds :
    computeSubcellBounds ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ⟨482903517083, 500000000000⟩ ⟨false, 2387477961582260015⟩
      ⟨200, 221⟩ ⟨1, 1⟩ ownCap1011BNS01G0B0 =
      some (⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩, ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩, ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩, ⟨⟨false, 103163709421973675⟩, ⟨false, 103163709421973675⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS01G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c
      ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 103163709421973675⟩, ⟨false, 103163709421973675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS01G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1350319405316966⟩, ⟨false, 77631508774368352⟩), (⟨false, 1463151839819403⟩, ⟨false, 76976775156472648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS01G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c
      ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 103163709421973675⟩, ⟨false, 103163709421973675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS01G0B0.lowPanels =
      [some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 4646912079803526⟩, ⟨false, 39463208763690123⟩), (⟨false, 4800914880617996⟩, ⟨false, 37378153498258048⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS01G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c
      ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 103163709421973675⟩, ⟨false, 103163709421973675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS01G0B0.lowPanels =
      [some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 5507175432658966⟩, ⟨false, 15524380445416551⟩), (⟨false, 5215580591032439⟩, ⟨false, 13527949024780253⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS01G0B0_low3 :
    evalSupportLowChunk16 [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c
      ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 103163709421973675⟩, ⟨false, 103163709421973675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS01G0B0.lowPanels =
      [some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3186357544905812⟩, ⟨false, 4074733707458930⟩), (⟨false, 2643614753051182⟩, ⟨false, 3141357062681736⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS01G0B0_low4 :
    evalSupportLowChunk16 [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c
      ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 103163709421973675⟩, ⟨false, 103163709421973675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS01G0B0.lowPanels =
      [some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 501557124290898⟩, ⟨false, 380486260604246⟩), (⟨false, 367027312689203⟩, ⟨false, 259007478546125⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS01G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c
      ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS01G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 292568331670872⟩, ⟨false, 169724189116124⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS01G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c
      ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS01G0B0.highPanels =
      [some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 17435655642245⟩, ⟨false, 8714007217427⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS01G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c
      ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS01G0B0.highPanels =
      [some ⟨⟨6651, 10240⟩, ⟨507981, 655360⟩, [⟨false, 917357531882721⟩, ⟨false, 657524163302380⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS01G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c
      ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS01G0B0.highPanels =
      [some ⟨⟨507981, 655360⟩, ⟨536613, 655360⟩, [⟨false, 1466670508551130⟩, ⟨false, 1209385203055557⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS01G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c
      ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS01G0B0.highPanels =
      [some ⟨⟨536613, 655360⟩, ⟨113049, 131072⟩, [⟨false, 2482134671128308⟩, ⟨false, 2208672041195512⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS01G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c
      ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011BNS01G0B0.highPanels =
      [some ⟨⟨113049, 131072⟩, ⟨593877, 655360⟩, [⟨false, 3154478834140150⟩, ⟨false, 2967536743243121⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS01G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c
      ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011BNS01G0B0.highPanels =
      [some ⟨⟨593877, 655360⟩, ⟨622509, 655360⟩, [⟨false, 2841720335535468⟩, ⟨false, 2773534350054188⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS01G0B0_high7 :
    evalSupportHighChunk16 [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c
      ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 ownCap1011BNS01G0B0.highPanels =
      [some ⟨⟨622509, 655360⟩, ⟨1023, 1024⟩, [⟨false, 1375966092998199⟩, ⟨false, 1368951871321371⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS01G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ⟨482903517083, 500000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨200, 221⟩ ⟨1, 1⟩ ownCap1011BNS01G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1350319405316966⟩, ⟨false, 77631508774368352⟩), (⟨false, 1463151839819403⟩, ⟨false, 76976775156472648⟩)]⟩,
      some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 4646912079803526⟩, ⟨false, 39463208763690123⟩), (⟨false, 4800914880617996⟩, ⟨false, 37378153498258048⟩)]⟩,
      some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 5507175432658966⟩, ⟨false, 15524380445416551⟩), (⟨false, 5215580591032439⟩, ⟨false, 13527949024780253⟩)]⟩,
      some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3186357544905812⟩, ⟨false, 4074733707458930⟩), (⟨false, 2643614753051182⟩, ⟨false, 3141357062681736⟩)]⟩,
      some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 501557124290898⟩, ⟨false, 380486260604246⟩), (⟨false, 367027312689203⟩, ⟨false, 259007478546125⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 292568331670872⟩, ⟨false, 169724189116124⟩]⟩,
      some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 17435655642245⟩, ⟨false, 8714007217427⟩]⟩,
      some ⟨⟨6651, 10240⟩, ⟨507981, 655360⟩, [⟨false, 917357531882721⟩, ⟨false, 657524163302380⟩]⟩,
      some ⟨⟨507981, 655360⟩, ⟨536613, 655360⟩, [⟨false, 1466670508551130⟩, ⟨false, 1209385203055557⟩]⟩,
      some ⟨⟨536613, 655360⟩, ⟨113049, 131072⟩, [⟨false, 2482134671128308⟩, ⟨false, 2208672041195512⟩]⟩,
      some ⟨⟨113049, 131072⟩, ⟨593877, 655360⟩, [⟨false, 3154478834140150⟩, ⟨false, 2967536743243121⟩]⟩,
      some ⟨⟨593877, 655360⟩, ⟨622509, 655360⟩, [⟨false, 2841720335535468⟩, ⟨false, 2773534350054188⟩]⟩,
      some ⟨⟨622509, 655360⟩, ⟨1023, 1024⟩, [⟨false, 1375966092998199⟩, ⟨false, 1368951871321371⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS01G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ⟨482903517083, 500000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2387477961582260015⟩ ⟨200, 221⟩ ⟨1, 1⟩ ownCap1011BNS01G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011BNS01G0B0_bds ownCap1011BNSl00_a0_eq ownCap1011BNSl00_endN_eq ownCap1011BNSl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 103163709421973675⟩, ⟨false, 103163709421973675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS01G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS01G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 103163709421973675⟩, ⟨false, 103163709421973675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS01G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS01G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 103163709421973675⟩, ⟨false, 103163709421973675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS01G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS01G0B0_low2 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 103163709421973675⟩, ⟨false, 103163709421973675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS01G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS01G0B0_low3 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 103163709421973675⟩, ⟨false, 103163709421973675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS01G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS01G0B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 103163709421973675⟩, ⟨false, 103163709421973675⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 (ownCap1011BNS01G0B0.lowPanels))) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS01G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS01G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS01G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS01G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS01G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS01G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS01G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS01G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS01G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS01G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011BNS01G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS01G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011BNS01G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS01G0B0_high6 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 (ownCap1011BNS01G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS01G0B0_high7 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ownCap1011BNS01G0B0.c ⟨⟨false, 2387477961582260015⟩, ⟨false, 2387477961582260015⟩⟩ ⟨⟨false, 1635478788155740379⟩, ⟨false, 1635478788155740379⟩⟩ ⟨⟨false, 9231114953771862⟩, ⟨false, 9231114953771862⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 8 (ownCap1011BNS01G0B0.highPanels))) = [])))))))))))))))))
    ownCap1011BNS01G0B0_fin

private theorem ownCap1011BNS01G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨441, 400⟩ ⟨221, 200⟩ ⟨12, 5⟩ ⟨482903517083, 500000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2387477961582260015⟩ ownCap1011BNS01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011BNS01G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011BNS01G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011BNS01G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011BNStrip01_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip01 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011BNStrip01_head ownCap1011BNStrip01_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011BNS01G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011BNS01G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011BNStrip02_dbase :
    computeStripDBaseHi ownCap1011BNStrip02.rhoLo ownCap1011BNStrip02.rhoHi ownCap1011BNStrip02.R
      ownCap1011BNStrip02.bRhoHiHi ownCap1011BNStrip02.bRhoLoHi ownCap1011BNStrip02.sRhoLo = some ⟨false, 2391411170539473218⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNStrip02_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip02 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS02G0_head :
    checkSupportHGroupHeader ⟨111, 100⟩ ownCap1011BNS02G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS02G0B0_bds :
    computeSubcellBounds ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ⟨964218549123, 1000000000000⟩ ⟨false, 2391411170539473218⟩
      ⟨100, 111⟩ ⟨1, 1⟩ ownCap1011BNS02G0B0 =
      some (⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩, ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩, ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩, ⟨⟨false, 105663959407670343⟩, ⟨false, 105663959407670343⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS02G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c
      ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 105663959407670343⟩, ⟨false, 105663959407670343⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS02G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1382293380927000⟩, ⟨false, 77631508774368352⟩), (⟨false, 1497800770508216⟩, ⟨false, 76976775156472648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS02G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c
      ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 105663959407670343⟩, ⟨false, 105663959407670343⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS02G0B0.lowPanels =
      [some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 4750109392084295⟩, ⟨false, 39463208763690123⟩), (⟨false, 4907593795753433⟩, ⟨false, 37378153498258048⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS02G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c
      ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 105663959407670343⟩, ⟨false, 105663959407670343⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS02G0B0.lowPanels =
      [some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 5617934133348280⟩, ⟨false, 15524380445416551⟩), (⟨false, 5320597772153759⟩, ⟨false, 13527949024780253⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS02G0B0_low3 :
    evalSupportLowChunk16 [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c
      ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 105663959407670343⟩, ⟨false, 105663959407670343⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS02G0B0.lowPanels =
      [some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3243204728912259⟩, ⟨false, 4074733707458930⟩), (⟨false, 2690754127684084⟩, ⟨false, 3141357062681736⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS02G0B0_low4 :
    evalSupportLowChunk16 [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c
      ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 105663959407670343⟩, ⟨false, 105663959407670343⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS02G0B0.lowPanels =
      [some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 511290178348725⟩, ⟨false, 380486260604246⟩), (⟨false, 374256349624369⟩, ⟨false, 259007478546125⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS02G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c
      ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS02G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 298581428006471⟩, ⟨false, 173395768718988⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS02G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c
      ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS02G0B0.highPanels =
      [some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 19022571661958⟩, ⟨false, 9506401431243⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS02G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c
      ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS02G0B0.highPanels =
      [some ⟨⟨6651, 10240⟩, ⟨507981, 655360⟩, [⟨false, 965069546682386⟩, ⟨false, 694638247866208⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS02G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c
      ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS02G0B0.highPanels =
      [some ⟨⟨507981, 655360⟩, ⟨536613, 655360⟩, [⟨false, 1518102972784098⟩, ⟨false, 1256016176595806⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS02G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c
      ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS02G0B0.highPanels =
      [some ⟨⟨536613, 655360⟩, ⟨113049, 131072⟩, [⟨false, 2546196174157672⟩, ⟨false, 2271339877345478⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS02G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c
      ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011BNS02G0B0.highPanels =
      [some ⟨⟨113049, 131072⟩, ⟨593877, 655360⟩, [⟨false, 3211010346404603⟩, ⟨false, 3025992311178044⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS02G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c
      ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011BNS02G0B0.highPanels =
      [some ⟨⟨593877, 655360⟩, ⟨622509, 655360⟩, [⟨false, 2872689259907384⟩, ⟨false, 2806751512381797⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS02G0B0_high7 :
    evalSupportHighChunk16 [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c
      ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 ownCap1011BNS02G0B0.highPanels =
      [some ⟨⟨622509, 655360⟩, ⟨1023, 1024⟩, [⟨false, 1382257867880932⟩, ⟨false, 1375830568903411⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS02G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ⟨964218549123, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨100, 111⟩ ⟨1, 1⟩ ownCap1011BNS02G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1382293380927000⟩, ⟨false, 77631508774368352⟩), (⟨false, 1497800770508216⟩, ⟨false, 76976775156472648⟩)]⟩,
      some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 4750109392084295⟩, ⟨false, 39463208763690123⟩), (⟨false, 4907593795753433⟩, ⟨false, 37378153498258048⟩)]⟩,
      some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 5617934133348280⟩, ⟨false, 15524380445416551⟩), (⟨false, 5320597772153759⟩, ⟨false, 13527949024780253⟩)]⟩,
      some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3243204728912259⟩, ⟨false, 4074733707458930⟩), (⟨false, 2690754127684084⟩, ⟨false, 3141357062681736⟩)]⟩,
      some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 511290178348725⟩, ⟨false, 380486260604246⟩), (⟨false, 374256349624369⟩, ⟨false, 259007478546125⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 298581428006471⟩, ⟨false, 173395768718988⟩]⟩,
      some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 19022571661958⟩, ⟨false, 9506401431243⟩]⟩,
      some ⟨⟨6651, 10240⟩, ⟨507981, 655360⟩, [⟨false, 965069546682386⟩, ⟨false, 694638247866208⟩]⟩,
      some ⟨⟨507981, 655360⟩, ⟨536613, 655360⟩, [⟨false, 1518102972784098⟩, ⟨false, 1256016176595806⟩]⟩,
      some ⟨⟨536613, 655360⟩, ⟨113049, 131072⟩, [⟨false, 2546196174157672⟩, ⟨false, 2271339877345478⟩]⟩,
      some ⟨⟨113049, 131072⟩, ⟨593877, 655360⟩, [⟨false, 3211010346404603⟩, ⟨false, 3025992311178044⟩]⟩,
      some ⟨⟨593877, 655360⟩, ⟨622509, 655360⟩, [⟨false, 2872689259907384⟩, ⟨false, 2806751512381797⟩]⟩,
      some ⟨⟨622509, 655360⟩, ⟨1023, 1024⟩, [⟨false, 1382257867880932⟩, ⟨false, 1375830568903411⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS02G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ⟨964218549123, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2391411170539473218⟩ ⟨100, 111⟩ ⟨1, 1⟩ ownCap1011BNS02G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011BNS02G0B0_bds ownCap1011BNSl00_a0_eq ownCap1011BNSl00_endN_eq ownCap1011BNSl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 105663959407670343⟩, ⟨false, 105663959407670343⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS02G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS02G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 105663959407670343⟩, ⟨false, 105663959407670343⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS02G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS02G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 105663959407670343⟩, ⟨false, 105663959407670343⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS02G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS02G0B0_low2 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 105663959407670343⟩, ⟨false, 105663959407670343⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS02G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS02G0B0_low3 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 105663959407670343⟩, ⟨false, 105663959407670343⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS02G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS02G0B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 105663959407670343⟩, ⟨false, 105663959407670343⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 (ownCap1011BNS02G0B0.lowPanels))) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS02G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS02G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS02G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS02G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS02G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS02G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS02G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS02G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS02G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS02G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011BNS02G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS02G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011BNS02G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS02G0B0_high6 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 (ownCap1011BNS02G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS02G0B0_high7 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ownCap1011BNS02G0B0.c ⟨⟨false, 2391411170539473218⟩, ⟨false, 2391411170539473218⟩⟩ ⟨⟨false, 1658457706419973399⟩, ⟨false, 1658457706419973399⟩⟩ ⟨⟨false, 9683983057903923⟩, ⟨false, 9683983057903923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 8 (ownCap1011BNS02G0B0.highPanels))) = [])))))))))))))))))
    ownCap1011BNS02G0B0_fin

private theorem ownCap1011BNS02G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨221, 200⟩ ⟨111, 100⟩ ⟨12, 5⟩ ⟨964218549123, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2391411170539473218⟩ ownCap1011BNS02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011BNS02G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011BNS02G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011BNS02G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011BNStrip02_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip02 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011BNStrip02_head ownCap1011BNStrip02_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011BNS02G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011BNS02G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011BNStrip03_dbase :
    computeStripDBaseHi ownCap1011BNStrip03.rhoLo ownCap1011BNStrip03.rhoHi ownCap1011BNStrip03.R
      ownCap1011BNStrip03.bRhoHiHi ownCap1011BNStrip03.bRhoLoHi ownCap1011BNStrip03.sRhoLo = some ⟨false, 2395348489562699095⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNStrip03_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip03 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS03G0_head :
    checkSupportHGroupHeader ⟨223, 200⟩ ownCap1011BNS03G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS03G0B0_bds :
    computeSubcellBounds ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ⟨481316814497, 500000000000⟩ ⟨false, 2395348489562699095⟩
      ⟨200, 223⟩ ⟨1, 1⟩ ownCap1011BNS03G0B0 =
      some (⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩, ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩, ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩, ⟨⟨false, 108112904372798812⟩, ⟨false, 108112904372798812⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS03G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c
      ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 108112904372798812⟩, ⟨false, 108112904372798812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS03G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1413549190640344⟩, ⟨false, 77631508774368352⟩), (⟨false, 1531671959930219⟩, ⟨false, 76976775156472648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS03G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c
      ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 108112904372798812⟩, ⟨false, 108112904372798812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS03G0B0.lowPanels =
      [some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 4850445796789764⟩, ⟨false, 39463208763690123⟩), (⟨false, 5011330158102191⟩, ⟨false, 37378153498258048⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS03G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c
      ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 108112904372798812⟩, ⟨false, 108112904372798812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS03G0B0.lowPanels =
      [some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 5724961377094257⟩, ⟨false, 15524380445416551⟩), (⟨false, 5422141397482800⟩, ⟨false, 13527949024780253⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS03G0B0_low3 :
    evalSupportLowChunk16 [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c
      ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 108112904372798812⟩, ⟨false, 108112904372798812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS03G0B0.lowPanels =
      [some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3298214028650571⟩, ⟨false, 4074733707458930⟩), (⟨false, 2736456403352198⟩, ⟨false, 3141357062681736⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS03G0B0_low4 :
    evalSupportLowChunk16 [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c
      ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 108112904372798812⟩, ⟨false, 108112904372798812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS03G0B0.lowPanels =
      [some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 520624734197142⟩, ⟨false, 380486260604246⟩), (⟨false, 381210665469013⟩, ⟨false, 259007478546125⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS03G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c
      ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS03G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 304742298503427⟩, ⟨false, 177158907772662⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS03G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c
      ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS03G0B0.highPanels =
      [some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 20812862561907⟩, ⟨false, 10411186545147⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS03G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c
      ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS03G0B0.highPanels =
      [some ⟨⟨6651, 10240⟩, ⟨1012383, 1310720⟩, [⟨false, 948600231970132⟩, ⟨false, 681454947395354⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS03G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c
      ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS03G0B0.highPanels =
      [some ⟨⟨1012383, 1310720⟩, ⟨1069647, 1310720⟩, [⟨false, 1507640760588433⟩, ⟨false, 1244800361410186⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS03G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c
      ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS03G0B0.highPanels =
      [some ⟨⟨1069647, 1310720⟩, ⟨1126911, 1310720⟩, [⟨false, 2549829305745792⟩, ⟨false, 2270996409786434⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS03G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c
      ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011BNS03G0B0.highPanels =
      [some ⟨⟨1126911, 1310720⟩, ⟨236835, 262144⟩, [⟨false, 3251072540236439⟩, ⟨false, 3060349361269329⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS03G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c
      ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011BNS03G0B0.highPanels =
      [some ⟨⟨236835, 262144⟩, ⟨1241439, 1310720⟩, [⟨false, 2962611575003202⟩, ⟨false, 2892723486344315⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS03G0B0_high7 :
    evalSupportHighChunk16 [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c
      ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 ownCap1011BNS03G0B0.highPanels =
      [some ⟨⟨1241439, 1310720⟩, ⟨1023, 1024⟩, [⟨false, 1535255549629111⟩, ⟨false, 1527938936905004⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS03G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ⟨481316814497, 500000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨200, 223⟩ ⟨1, 1⟩ ownCap1011BNS03G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1413549190640344⟩, ⟨false, 77631508774368352⟩), (⟨false, 1531671959930219⟩, ⟨false, 76976775156472648⟩)]⟩,
      some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 4850445796789764⟩, ⟨false, 39463208763690123⟩), (⟨false, 5011330158102191⟩, ⟨false, 37378153498258048⟩)]⟩,
      some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 5724961377094257⟩, ⟨false, 15524380445416551⟩), (⟨false, 5422141397482800⟩, ⟨false, 13527949024780253⟩)]⟩,
      some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3298214028650571⟩, ⟨false, 4074733707458930⟩), (⟨false, 2736456403352198⟩, ⟨false, 3141357062681736⟩)]⟩,
      some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 520624734197142⟩, ⟨false, 380486260604246⟩), (⟨false, 381210665469013⟩, ⟨false, 259007478546125⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 304742298503427⟩, ⟨false, 177158907772662⟩]⟩,
      some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 20812862561907⟩, ⟨false, 10411186545147⟩]⟩,
      some ⟨⟨6651, 10240⟩, ⟨1012383, 1310720⟩, [⟨false, 948600231970132⟩, ⟨false, 681454947395354⟩]⟩,
      some ⟨⟨1012383, 1310720⟩, ⟨1069647, 1310720⟩, [⟨false, 1507640760588433⟩, ⟨false, 1244800361410186⟩]⟩,
      some ⟨⟨1069647, 1310720⟩, ⟨1126911, 1310720⟩, [⟨false, 2549829305745792⟩, ⟨false, 2270996409786434⟩]⟩,
      some ⟨⟨1126911, 1310720⟩, ⟨236835, 262144⟩, [⟨false, 3251072540236439⟩, ⟨false, 3060349361269329⟩]⟩,
      some ⟨⟨236835, 262144⟩, ⟨1241439, 1310720⟩, [⟨false, 2962611575003202⟩, ⟨false, 2892723486344315⟩]⟩,
      some ⟨⟨1241439, 1310720⟩, ⟨1023, 1024⟩, [⟨false, 1535255549629111⟩, ⟨false, 1527938936905004⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS03G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ⟨481316814497, 500000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2395348489562699095⟩ ⟨200, 223⟩ ⟨1, 1⟩ ownCap1011BNS03G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011BNS03G0B0_bds ownCap1011BNSl00_a0_eq ownCap1011BNSl00_endN_eq ownCap1011BNSl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 108112904372798812⟩, ⟨false, 108112904372798812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS03G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS03G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 108112904372798812⟩, ⟨false, 108112904372798812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS03G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS03G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 108112904372798812⟩, ⟨false, 108112904372798812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS03G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS03G0B0_low2 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 108112904372798812⟩, ⟨false, 108112904372798812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS03G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS03G0B0_low3 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 108112904372798812⟩, ⟨false, 108112904372798812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS03G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS03G0B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 108112904372798812⟩, ⟨false, 108112904372798812⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 (ownCap1011BNS03G0B0.lowPanels))) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS03G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS03G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS03G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS03G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS03G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS03G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS03G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS03G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS03G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS03G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011BNS03G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS03G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011BNS03G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS03G0B0_high6 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 (ownCap1011BNS03G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS03G0B0_high7 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ownCap1011BNS03G0B0.c ⟨⟨false, 2395348489562699095⟩, ⟨false, 2395348489562699095⟩⟩ ⟨⟨false, 1681436624684206418⟩, ⟨false, 1681436624684206418⟩⟩ ⟨⟨false, 10138071018033230⟩, ⟨false, 10138071018033230⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 8 (ownCap1011BNS03G0B0.highPanels))) = [])))))))))))))))))
    ownCap1011BNS03G0B0_fin

private theorem ownCap1011BNS03G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨111, 100⟩ ⟨223, 200⟩ ⟨12, 5⟩ ⟨481316814497, 500000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2395348489562699095⟩ ownCap1011BNS03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011BNS03G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011BNS03G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011BNS03G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011BNStrip03_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip03 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011BNStrip03_head ownCap1011BNStrip03_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011BNS03G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011BNS03G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011BNStrip04_dbase :
    computeStripDBaseHi ownCap1011BNStrip04.rhoLo ownCap1011BNStrip04.rhoHi ownCap1011BNStrip04.R
      ownCap1011BNStrip04.bRhoHiHi ownCap1011BNStrip04.bRhoLoHi ownCap1011BNStrip04.sRhoLo = some ⟨false, 2399289911235193607⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNStrip04_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip04 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS04G0_head :
    checkSupportHGroupHeader ⟨28, 25⟩ ownCap1011BNS04G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS04G0B0_bds :
    computeSubcellBounds ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ⟨480526133673, 500000000000⟩ ⟨false, 2399289911235193607⟩
      ⟨25, 28⟩ ⟨1, 1⟩ ownCap1011BNS04G0B0 =
      some (⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩, ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩, ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩, ⟨⟨false, 110513962794805691⟩, ⟨false, 110513962794805691⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS04G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c
      ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 110513962794805691⟩, ⟨false, 110513962794805691⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS04G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1444210950023959⟩, ⟨false, 77631508774368352⟩), (⟨false, 1564899345462041⟩, ⟨false, 76976775156472648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS04G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c
      ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 110513962794805691⟩, ⟨false, 110513962794805691⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS04G0B0.lowPanels =
      [some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 4949031313587103⟩, ⟨false, 39463208763690123⟩), (⟨false, 5113256012340455⟩, ⟨false, 37378153498258048⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS04G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c
      ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 110513962794805691⟩, ⟨false, 110513962794805691⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS04G0B0.lowPanels =
      [some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 5830396723439401⟩, ⟨false, 15524380445416551⟩), (⟨false, 5522175418455052⟩, ⟨false, 13527949024780253⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS04G0B0_low3 :
    evalSupportLowChunk16 [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c
      ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 110513962794805691⟩, ⟨false, 110513962794805691⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS04G0B0.lowPanels =
      [some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3352585574481182⟩, ⟨false, 4074733707458930⟩), (⟨false, 2781626726601218⟩, ⟨false, 3141357062681736⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS04G0B0_low4 :
    evalSupportLowChunk16 [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c
      ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 110513962794805691⟩, ⟨false, 110513962794805691⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS04G0B0.lowPanels =
      [some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 529935190027937⟩, ⟨false, 380486260604246⟩), (⟨false, 388259231008109⟩, ⟨false, 259007478546125⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS04G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c
      ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS04G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 311055516154951⟩, ⟨false, 181016297388916⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS04G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c
      ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS04G0B0.highPanels =
      [some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 22790013847892⟩, ⟨false, 11431627135041⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS04G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c
      ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS04G0B0.highPanels =
      [some ⟨⟨6651, 10240⟩, ⟨1012383, 1310720⟩, [⟨false, 997295950857227⟩, ⟨false, 719439219707604⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS04G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c
      ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS04G0B0.highPanels =
      [some ⟨⟨1012383, 1310720⟩, ⟨1069647, 1310720⟩, [⟨false, 1559968381838458⟩, ⟨false, 1292305249303064⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS04G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c
      ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS04G0B0.highPanels =
      [some ⟨⟨1069647, 1310720⟩, ⟨1126911, 1310720⟩, [⟨false, 2614987412780919⟩, ⟨false, 2334795464947409⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS04G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c
      ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011BNS04G0B0.highPanels =
      [some ⟨⟨1126911, 1310720⟩, ⟨236835, 262144⟩, [⟨false, 3308718765251940⟩, ⟨false, 3119995161156636⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS04G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c
      ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011BNS04G0B0.highPanels =
      [some ⟨⟨236835, 262144⟩, ⟨1241439, 1310720⟩, [⟨false, 2994453044302615⟩, ⟨false, 2926890406312360⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS04G0B0_high7 :
    evalSupportHighChunk16 [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c
      ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 ownCap1011BNS04G0B0.highPanels =
      [some ⟨⟨1241439, 1310720⟩, ⟨1023, 1024⟩, [⟨false, 1541947844075982⟩, ⟨false, 1535257390252469⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS04G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ⟨480526133673, 500000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨25, 28⟩ ⟨1, 1⟩ ownCap1011BNS04G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1444210950023959⟩, ⟨false, 77631508774368352⟩), (⟨false, 1564899345462041⟩, ⟨false, 76976775156472648⟩)]⟩,
      some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 4949031313587103⟩, ⟨false, 39463208763690123⟩), (⟨false, 5113256012340455⟩, ⟨false, 37378153498258048⟩)]⟩,
      some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 5830396723439401⟩, ⟨false, 15524380445416551⟩), (⟨false, 5522175418455052⟩, ⟨false, 13527949024780253⟩)]⟩,
      some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3352585574481182⟩, ⟨false, 4074733707458930⟩), (⟨false, 2781626726601218⟩, ⟨false, 3141357062681736⟩)]⟩,
      some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 529935190027937⟩, ⟨false, 380486260604246⟩), (⟨false, 388259231008109⟩, ⟨false, 259007478546125⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 311055516154951⟩, ⟨false, 181016297388916⟩]⟩,
      some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 22790013847892⟩, ⟨false, 11431627135041⟩]⟩,
      some ⟨⟨6651, 10240⟩, ⟨1012383, 1310720⟩, [⟨false, 997295950857227⟩, ⟨false, 719439219707604⟩]⟩,
      some ⟨⟨1012383, 1310720⟩, ⟨1069647, 1310720⟩, [⟨false, 1559968381838458⟩, ⟨false, 1292305249303064⟩]⟩,
      some ⟨⟨1069647, 1310720⟩, ⟨1126911, 1310720⟩, [⟨false, 2614987412780919⟩, ⟨false, 2334795464947409⟩]⟩,
      some ⟨⟨1126911, 1310720⟩, ⟨236835, 262144⟩, [⟨false, 3308718765251940⟩, ⟨false, 3119995161156636⟩]⟩,
      some ⟨⟨236835, 262144⟩, ⟨1241439, 1310720⟩, [⟨false, 2994453044302615⟩, ⟨false, 2926890406312360⟩]⟩,
      some ⟨⟨1241439, 1310720⟩, ⟨1023, 1024⟩, [⟨false, 1541947844075982⟩, ⟨false, 1535257390252469⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS04G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ⟨480526133673, 500000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2399289911235193607⟩ ⟨25, 28⟩ ⟨1, 1⟩ ownCap1011BNS04G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011BNS04G0B0_bds ownCap1011BNSl00_a0_eq ownCap1011BNSl00_endN_eq ownCap1011BNSl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 110513962794805691⟩, ⟨false, 110513962794805691⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS04G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS04G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 110513962794805691⟩, ⟨false, 110513962794805691⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS04G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS04G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 110513962794805691⟩, ⟨false, 110513962794805691⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS04G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS04G0B0_low2 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 110513962794805691⟩, ⟨false, 110513962794805691⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS04G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS04G0B0_low3 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 110513962794805691⟩, ⟨false, 110513962794805691⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS04G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS04G0B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 110513962794805691⟩, ⟨false, 110513962794805691⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 (ownCap1011BNS04G0B0.lowPanels))) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS04G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS04G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS04G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS04G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS04G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS04G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS04G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS04G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS04G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS04G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011BNS04G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS04G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011BNS04G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS04G0B0_high6 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 (ownCap1011BNS04G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS04G0B0_high7 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ownCap1011BNS04G0B0.c ⟨⟨false, 2399289911235193607⟩, ⟨false, 2399289911235193607⟩⟩ ⟨⟨false, 1704415542948439438⟩, ⟨false, 1704415542948439438⟩⟩ ⟨⟨false, 10593380315840770⟩, ⟨false, 10593380315840770⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 8 (ownCap1011BNS04G0B0.highPanels))) = [])))))))))))))))))
    ownCap1011BNS04G0B0_fin

private theorem ownCap1011BNS04G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨223, 200⟩ ⟨28, 25⟩ ⟨12, 5⟩ ⟨480526133673, 500000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2399289911235193607⟩ ownCap1011BNS04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011BNS04G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011BNS04G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011BNS04G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011BNStrip04_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip04 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011BNStrip04_head ownCap1011BNStrip04_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011BNS04G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011BNS04G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011BNStrip05_dbase :
    computeStripDBaseHi ownCap1011BNStrip05.rhoLo ownCap1011BNStrip05.rhoHi ownCap1011BNStrip05.R
      ownCap1011BNStrip05.bRhoHiHi ownCap1011BNStrip05.bRhoLoHi ownCap1011BNStrip05.sRhoLo = some ⟨false, 2403235428127530577⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNStrip05_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip05 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS05G0_head :
    checkSupportHGroupHeader ⟨9, 8⟩ ownCap1011BNS05G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS05G0B0_bds :
    computeSubcellBounds ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ⟨191894891547, 200000000000⟩ ⟨false, 2403235428127530577⟩
      ⟨8, 9⟩ ⟨1, 1⟩ ownCap1011BNS05G0B0 =
      some (⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩, ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩, ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩, ⟨⟨false, 112870198294336085⟩, ⟨false, 112870198294336085⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS05G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c
      ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 112870198294336085⟩, ⟨false, 112870198294336085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS05G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1474315846478420⟩, ⟨false, 77631508774368352⟩), (⟨false, 1597523233271721⟩, ⟨false, 76976775156472648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS05G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c
      ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 112870198294336085⟩, ⟨false, 112870198294336085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS05G0B0.lowPanels =
      [some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 5045969370648111⟩, ⟨false, 39463208763690123⟩), (⟨false, 5213478385188489⟩, ⟨false, 37378153498258048⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS05G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c
      ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 112870198294336085⟩, ⟨false, 112870198294336085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS05G0B0.lowPanels =
      [some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 5934326895410845⟩, ⟨false, 15524380445416551⟩), (⟨false, 5620782257427989⟩, ⟨false, 13527949024780253⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS05G0B0_low3 :
    evalSupportLowChunk16 [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c
      ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 112870198294336085⟩, ⟨false, 112870198294336085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS05G0B0.lowPanels =
      [some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3406352068884863⟩, ⟨false, 4074733707458930⟩), (⟨false, 2826390108093408⟩, ⟨false, 3141357062681736⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS05G0B0_low4 :
    evalSupportLowChunk16 [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c
      ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 112870198294336085⟩, ⟨false, 112870198294336085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS05G0B0.lowPanels =
      [some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 539224870864160⟩, ⟨false, 380486260604246⟩), (⟨false, 395408491806222⟩, ⟨false, 259007478546125⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS05G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c
      ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS05G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 317526509099698⟩, ⟨false, 184971246897668⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS05G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c
      ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS05G0B0.highPanels =
      [some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 24934642707053⟩, ⟨false, 12541799531878⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS05G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c
      ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS05G0B0.highPanels =
      [some ⟨⟨6651, 10240⟩, ⟨1012383, 1310720⟩, [⟨false, 1047802667280309⟩, ⟨false, 759003723429494⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS05G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c
      ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS05G0B0.highPanels =
      [some ⟨⟨1012383, 1310720⟩, ⟨1069647, 1310720⟩, [⟨false, 1613350547954670⟩, ⟨false, 1340929111014035⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS05G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c
      ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS05G0B0.highPanels =
      [some ⟨⟨1069647, 1310720⟩, ⟨1126911, 1310720⟩, [⟨false, 2680802275056449⟩, ⟨false, 2399396686479784⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS05G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c
      ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011BNS05G0B0.highPanels =
      [some ⟨⟨1126911, 1310720⟩, ⟨236835, 262144⟩, [⟨false, 3366323634983042⟩, ⟨false, 3179700636980354⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS05G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c
      ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011BNS05G0B0.highPanels =
      [some ⟨⟨236835, 262144⟩, ⟨1241439, 1310720⟩, [⟨false, 3025796229044104⟩, ⟨false, 2960557723101022⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS05G0B0_high7 :
    evalSupportHighChunk16 [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c
      ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 ownCap1011BNS05G0B0.highPanels =
      [some ⟨⟨1241439, 1310720⟩, ⟨1023, 1024⟩, [⟨false, 1548296370979933⟩, ⟨false, 1542203020312655⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS05G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ⟨191894891547, 200000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨8, 9⟩ ⟨1, 1⟩ ownCap1011BNS05G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1474315846478420⟩, ⟨false, 77631508774368352⟩), (⟨false, 1597523233271721⟩, ⟨false, 76976775156472648⟩)]⟩,
      some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 5045969370648111⟩, ⟨false, 39463208763690123⟩), (⟨false, 5213478385188489⟩, ⟨false, 37378153498258048⟩)]⟩,
      some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 5934326895410845⟩, ⟨false, 15524380445416551⟩), (⟨false, 5620782257427989⟩, ⟨false, 13527949024780253⟩)]⟩,
      some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3406352068884863⟩, ⟨false, 4074733707458930⟩), (⟨false, 2826390108093408⟩, ⟨false, 3141357062681736⟩)]⟩,
      some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 539224870864160⟩, ⟨false, 380486260604246⟩), (⟨false, 395408491806222⟩, ⟨false, 259007478546125⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 317526509099698⟩, ⟨false, 184971246897668⟩]⟩,
      some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 24934642707053⟩, ⟨false, 12541799531878⟩]⟩,
      some ⟨⟨6651, 10240⟩, ⟨1012383, 1310720⟩, [⟨false, 1047802667280309⟩, ⟨false, 759003723429494⟩]⟩,
      some ⟨⟨1012383, 1310720⟩, ⟨1069647, 1310720⟩, [⟨false, 1613350547954670⟩, ⟨false, 1340929111014035⟩]⟩,
      some ⟨⟨1069647, 1310720⟩, ⟨1126911, 1310720⟩, [⟨false, 2680802275056449⟩, ⟨false, 2399396686479784⟩]⟩,
      some ⟨⟨1126911, 1310720⟩, ⟨236835, 262144⟩, [⟨false, 3366323634983042⟩, ⟨false, 3179700636980354⟩]⟩,
      some ⟨⟨236835, 262144⟩, ⟨1241439, 1310720⟩, [⟨false, 3025796229044104⟩, ⟨false, 2960557723101022⟩]⟩,
      some ⟨⟨1241439, 1310720⟩, ⟨1023, 1024⟩, [⟨false, 1548296370979933⟩, ⟨false, 1542203020312655⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS05G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ⟨191894891547, 200000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2403235428127530577⟩ ⟨8, 9⟩ ⟨1, 1⟩ ownCap1011BNS05G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011BNS05G0B0_bds ownCap1011BNSl00_a0_eq ownCap1011BNSl00_endN_eq ownCap1011BNSl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 112870198294336085⟩, ⟨false, 112870198294336085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS05G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS05G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 112870198294336085⟩, ⟨false, 112870198294336085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS05G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS05G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 112870198294336085⟩, ⟨false, 112870198294336085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS05G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS05G0B0_low2 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 112870198294336085⟩, ⟨false, 112870198294336085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS05G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS05G0B0_low3 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 112870198294336085⟩, ⟨false, 112870198294336085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS05G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS05G0B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 112870198294336085⟩, ⟨false, 112870198294336085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 (ownCap1011BNS05G0B0.lowPanels))) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS05G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS05G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS05G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS05G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS05G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS05G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS05G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS05G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS05G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS05G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011BNS05G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS05G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011BNS05G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS05G0B0_high6 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 (ownCap1011BNS05G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS05G0B0_high7 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ownCap1011BNS05G0B0.c ⟨⟨false, 2403235428127530577⟩, ⟨false, 2403235428127530577⟩⟩ ⟨⟨false, 1727394461212672453⟩, ⟨false, 1727394461212672453⟩⟩ ⟨⟨false, 11049912428641059⟩, ⟨false, 11049912428641059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 8 (ownCap1011BNS05G0B0.highPanels))) = [])))))))))))))))))
    ownCap1011BNS05G0B0_fin

private theorem ownCap1011BNS05G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨28, 25⟩ ⟨9, 8⟩ ⟨12, 5⟩ ⟨191894891547, 200000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2403235428127530577⟩ ownCap1011BNS05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011BNS05G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011BNS05G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011BNS05G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011BNStrip05_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip05 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011BNStrip05_head ownCap1011BNStrip05_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011BNS05G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011BNS05G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011BNStrip06_dbase :
    computeStripDBaseHi ownCap1011BNStrip06.rhoLo ownCap1011BNStrip06.rhoHi ownCap1011BNStrip06.R
      ownCap1011BNStrip06.bRhoHiHi ownCap1011BNStrip06.bRhoLoHi ownCap1011BNStrip06.sRhoLo = some ⟨false, 2407185032801060459⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNStrip06_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip06 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS06G0_head :
    checkSupportHGroupHeader ⟨113, 100⟩ ownCap1011BNS06G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS06G0B0_bds :
    computeSubcellBounds ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ⟨957900193709, 1000000000000⟩ ⟨false, 2407185032801060459⟩
      ⟨100, 113⟩ ⟨1, 1⟩ ownCap1011BNS06G0B0 =
      some (⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩, ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩, ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩, ⟨⟨false, 115184368996348019⟩, ⟨false, 115184368996348019⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS06G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c
      ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 115184368996348019⟩, ⟨false, 115184368996348019⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS06G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1503897441003044⟩, ⟨false, 77631508774368352⟩), (⟨false, 1629579998648919⟩, ⟨false, 76976775156472648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS06G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c
      ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 115184368996348019⟩, ⟨false, 115184368996348019⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS06G0B0.lowPanels =
      [some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 5141353903565481⟩, ⟨false, 39463208763690123⟩), (⟨false, 5312094489052968⟩, ⟨false, 37378153498258048⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS06G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c
      ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 115184368996348019⟩, ⟨false, 115184368996348019⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS06G0B0.lowPanels =
      [some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 6036831455703159⟩, ⟨false, 15524380445416551⟩), (⟨false, 5718037526991472⟩, ⟨false, 13527949024780253⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS06G0B0_low3 :
    evalSupportLowChunk16 [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c
      ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 115184368996348019⟩, ⟨false, 115184368996348019⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS06G0B0.lowPanels =
      [some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3459543854654215⟩, ⟨false, 4074733707458930⟩), (⟨false, 2870869434855107⟩, ⟨false, 3141357062681736⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS06G0B0_low4 :
    evalSupportLowChunk16 [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c
      ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 115184368996348019⟩, ⟨false, 115184368996348019⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS06G0B0.lowPanels =
      [some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 548565881912497⟩, ⟨false, 380486260604246⟩), (⟨false, 402558039807451⟩, ⟨false, 259007478546125⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS06G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c
      ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS06G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 324160971722319⟩, ⟨false, 189027236728317⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS06G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c
      ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS06G0B0.highPanels =
      [some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 27290305311393⟩, ⟨false, 13771507296169⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS06G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c
      ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS06G0B0.highPanels =
      [some ⟨⟨6651, 10240⟩, ⟨201045, 262144⟩, [⟨false, 962320419200506⟩, ⟨false, 691571259539640⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS06G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c
      ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS06G0B0.highPanels =
      [some ⟨⟨201045, 262144⟩, ⟨1062489, 1310720⟩, [⟨false, 1537399785289771⟩, ⟨false, 1268355072961385⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS06G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c
      ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS06G0B0.highPanels =
      [some ⟨⟨1062489, 1310720⟩, ⟨1119753, 1310720⟩, [⟨false, 2619675799436881⟩, ⟨false, 2331558380050566⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS06G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c
      ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011BNS06G0B0.highPanels =
      [some ⟨⟨1119753, 1310720⟩, ⟨1177017, 1310720⟩, [⟨false, 3385822996137778⟩, ⟨false, 3185557598430001⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS06G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c
      ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011BNS06G0B0.highPanels =
      [some ⟨⟨1177017, 1310720⟩, ⟨1234281, 1310720⟩, [⟨false, 3171837632491969⟩, ⟨false, 3096170875769293⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS06G0B0_high7 :
    evalSupportHighChunk16 [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c
      ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 ownCap1011BNS06G0B0.highPanels =
      [some ⟨⟨1234281, 1310720⟩, ⟨323781, 327680⟩, [⟨false, 1791732824908296⟩, ⟨false, 1783164986408031⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS06G0B0_high8 :
    evalSupportHighChunk16 [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c
      ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 8 ownCap1011BNS06G0B0.highPanels =
      [some ⟨⟨323781, 327680⟩, ⟨1023, 1024⟩, [⟨false, 81070735540016⟩, ⟨false, 81070735540016⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS06G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ⟨957900193709, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨100, 113⟩ ⟨1, 1⟩ ownCap1011BNS06G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1503897441003044⟩, ⟨false, 77631508774368352⟩), (⟨false, 1629579998648919⟩, ⟨false, 76976775156472648⟩)]⟩,
      some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 5141353903565481⟩, ⟨false, 39463208763690123⟩), (⟨false, 5312094489052968⟩, ⟨false, 37378153498258048⟩)]⟩,
      some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 6036831455703159⟩, ⟨false, 15524380445416551⟩), (⟨false, 5718037526991472⟩, ⟨false, 13527949024780253⟩)]⟩,
      some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3459543854654215⟩, ⟨false, 4074733707458930⟩), (⟨false, 2870869434855107⟩, ⟨false, 3141357062681736⟩)]⟩,
      some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 548565881912497⟩, ⟨false, 380486260604246⟩), (⟨false, 402558039807451⟩, ⟨false, 259007478546125⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 324160971722319⟩, ⟨false, 189027236728317⟩]⟩,
      some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 27290305311393⟩, ⟨false, 13771507296169⟩]⟩,
      some ⟨⟨6651, 10240⟩, ⟨201045, 262144⟩, [⟨false, 962320419200506⟩, ⟨false, 691571259539640⟩]⟩,
      some ⟨⟨201045, 262144⟩, ⟨1062489, 1310720⟩, [⟨false, 1537399785289771⟩, ⟨false, 1268355072961385⟩]⟩,
      some ⟨⟨1062489, 1310720⟩, ⟨1119753, 1310720⟩, [⟨false, 2619675799436881⟩, ⟨false, 2331558380050566⟩]⟩,
      some ⟨⟨1119753, 1310720⟩, ⟨1177017, 1310720⟩, [⟨false, 3385822996137778⟩, ⟨false, 3185557598430001⟩]⟩,
      some ⟨⟨1177017, 1310720⟩, ⟨1234281, 1310720⟩, [⟨false, 3171837632491969⟩, ⟨false, 3096170875769293⟩]⟩,
      some ⟨⟨1234281, 1310720⟩, ⟨323781, 327680⟩, [⟨false, 1791732824908296⟩, ⟨false, 1783164986408031⟩]⟩,
      some ⟨⟨323781, 327680⟩, ⟨1023, 1024⟩, [⟨false, 81070735540016⟩, ⟨false, 81070735540016⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS06G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ⟨957900193709, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2407185032801060459⟩ ⟨100, 113⟩ ⟨1, 1⟩ ownCap1011BNS06G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011BNS06G0B0_bds ownCap1011BNSl00_a0_eq ownCap1011BNSl00_endN_eq ownCap1011BNSl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 115184368996348019⟩, ⟨false, 115184368996348019⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS06G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS06G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 115184368996348019⟩, ⟨false, 115184368996348019⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS06G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS06G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 115184368996348019⟩, ⟨false, 115184368996348019⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS06G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS06G0B0_low2 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 115184368996348019⟩, ⟨false, 115184368996348019⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS06G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS06G0B0_low3 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 115184368996348019⟩, ⟨false, 115184368996348019⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS06G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS06G0B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 115184368996348019⟩, ⟨false, 115184368996348019⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 (ownCap1011BNS06G0B0.lowPanels))) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS06G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS06G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS06G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS06G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS06G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS06G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS06G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS06G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS06G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS06G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011BNS06G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS06G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011BNS06G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS06G0B0_high6 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 (ownCap1011BNS06G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS06G0B0_high7 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 8 (ownCap1011BNS06G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS06G0B0_high8 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ownCap1011BNS06G0B0.c ⟨⟨false, 2407185032801060459⟩, ⟨false, 2407185032801060459⟩⟩ ⟨⟨false, 1750373379476905473⟩, ⟨false, 1750373379476905473⟩⟩ ⟨⟨false, 11507668829207183⟩, ⟨false, 11507668829207183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 9 (ownCap1011BNS06G0B0.highPanels))) = [])))))))))))))))))))
    ownCap1011BNS06G0B0_fin

private theorem ownCap1011BNS06G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨9, 8⟩ ⟨113, 100⟩ ⟨12, 5⟩ ⟨957900193709, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2407185032801060459⟩ ownCap1011BNS06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011BNS06G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011BNS06G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011BNS06G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011BNStrip06_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip06 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011BNStrip06_head ownCap1011BNStrip06_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011BNS06G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011BNS06G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011BNStrip07_dbase :
    computeStripDBaseHi ownCap1011BNStrip07.rhoLo ownCap1011BNStrip07.rhoHi ownCap1011BNStrip07.R
      ownCap1011BNStrip07.bRhoHiHi ownCap1011BNStrip07.bRhoLoHi ownCap1011BNStrip07.sRhoLo = some ⟨false, 2411138717804451569⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNStrip07_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip07 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS07G0_head :
    checkSupportHGroupHeader ⟨227, 200⟩ ownCap1011BNS07G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS07G0B0_bds :
    computeSubcellBounds ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ⟨191265893761, 200000000000⟩ ⟨false, 2411138717804451569⟩
      ⟨200, 227⟩ ⟨1, 1⟩ ownCap1011BNS07G0B0 =
      some (⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩, ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩, ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩, ⟨⟨false, 117458968409585429⟩, ⟨false, 117458968409585429⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS07G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c
      ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 117458968409585429⟩, ⟨false, 117458968409585429⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS07G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1532986143184458⟩, ⟨false, 77631508774368352⟩), (⟨false, 1661102600917999⟩, ⟨false, 76976775156472648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS07G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c
      ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 117458968409585429⟩, ⟨false, 117458968409585429⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS07G0B0.lowPanels =
      [some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 5235270550832943⟩, ⟨false, 39463208763690123⟩), (⟨false, 5409192938468902⟩, ⟨false, 37378153498258048⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS07G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c
      ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 117458968409585429⟩, ⟨false, 117458968409585429⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS07G0B0.lowPanels =
      [some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 6137983586576988⟩, ⟨false, 15524380445416551⟩), (⟨false, 5814010779762942⟩, ⟨false, 13527949024780253⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS07G0B0_low3 :
    evalSupportLowChunk16 [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c
      ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 117458968409585429⟩, ⟨false, 117458968409585429⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS07G0B0.lowPanels =
      [some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3512227702494378⟩, ⟨false, 4074733707458930⟩), (⟨false, 2915098034410628⟩, ⟨false, 3141357062681736⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS07G0B0_low4 :
    evalSupportLowChunk16 [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c
      ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 117458968409585429⟩, ⟨false, 117458968409585429⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS07G0B0.lowPanels =
      [some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 558078889733554⟩, ⟨false, 380486260604246⟩), (⟨false, 409707975773335⟩, ⟨false, 259007478546125⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS07G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c
      ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS07G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 330964948529870⟩, ⟨false, 193187961510425⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS07G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c
      ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS07G0B0.highPanels =
      [some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 29868918411427⟩, ⟨false, 15128364804822⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS07G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c
      ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS07G0B0.highPanels =
      [some ⟨⟨6651, 10240⟩, ⟨201045, 262144⟩, [⟨false, 1011094085623790⟩, ⟨false, 729668777180624⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS07G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c
      ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS07G0B0.highPanels =
      [some ⟨⟨201045, 262144⟩, ⟨1062489, 1310720⟩, [⟨false, 1590429114996966⟩, ⟨false, 1316458721666313⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS07G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c
      ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS07G0B0.highPanels =
      [some ⟨⟨1062489, 1310720⟩, ⟨1119753, 1310720⟩, [⟨false, 2686320717937804⟩, ⟨false, 2396767225729127⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS07G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c
      ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011BNS07G0B0.highPanels =
      [some ⟨⟨1119753, 1310720⟩, ⟨1177017, 1310720⟩, [⟨false, 3445693926918952⟩, ⟨false, 3247473395878881⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS07G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c
      ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011BNS07G0B0.highPanels =
      [some ⟨⟨1177017, 1310720⟩, ⟨1234281, 1310720⟩, [⟨false, 3205896712684629⟩, ⟨false, 3132707191855797⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS07G0B0_high7 :
    evalSupportHighChunk16 [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c
      ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 ownCap1011BNS07G0B0.highPanels =
      [some ⟨⟨1234281, 1310720⟩, ⟨323781, 327680⟩, [⟨false, 1799540059670522⟩, ⟨false, 1791702546198010⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS07G0B0_high8 :
    evalSupportHighChunk16 [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c
      ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 8 ownCap1011BNS07G0B0.highPanels =
      [some ⟨⟨323781, 327680⟩, ⟨1023, 1024⟩, [⟨false, 81070735540016⟩, ⟨false, 81070735540016⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS07G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ⟨191265893761, 200000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨200, 227⟩ ⟨1, 1⟩ ownCap1011BNS07G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1532986143184458⟩, ⟨false, 77631508774368352⟩), (⟨false, 1661102600917999⟩, ⟨false, 76976775156472648⟩)]⟩,
      some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 5235270550832943⟩, ⟨false, 39463208763690123⟩), (⟨false, 5409192938468902⟩, ⟨false, 37378153498258048⟩)]⟩,
      some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 6137983586576988⟩, ⟨false, 15524380445416551⟩), (⟨false, 5814010779762942⟩, ⟨false, 13527949024780253⟩)]⟩,
      some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3512227702494378⟩, ⟨false, 4074733707458930⟩), (⟨false, 2915098034410628⟩, ⟨false, 3141357062681736⟩)]⟩,
      some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 558078889733554⟩, ⟨false, 380486260604246⟩), (⟨false, 409707975773335⟩, ⟨false, 259007478546125⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 330964948529870⟩, ⟨false, 193187961510425⟩]⟩,
      some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 29868918411427⟩, ⟨false, 15128364804822⟩]⟩,
      some ⟨⟨6651, 10240⟩, ⟨201045, 262144⟩, [⟨false, 1011094085623790⟩, ⟨false, 729668777180624⟩]⟩,
      some ⟨⟨201045, 262144⟩, ⟨1062489, 1310720⟩, [⟨false, 1590429114996966⟩, ⟨false, 1316458721666313⟩]⟩,
      some ⟨⟨1062489, 1310720⟩, ⟨1119753, 1310720⟩, [⟨false, 2686320717937804⟩, ⟨false, 2396767225729127⟩]⟩,
      some ⟨⟨1119753, 1310720⟩, ⟨1177017, 1310720⟩, [⟨false, 3445693926918952⟩, ⟨false, 3247473395878881⟩]⟩,
      some ⟨⟨1177017, 1310720⟩, ⟨1234281, 1310720⟩, [⟨false, 3205896712684629⟩, ⟨false, 3132707191855797⟩]⟩,
      some ⟨⟨1234281, 1310720⟩, ⟨323781, 327680⟩, [⟨false, 1799540059670522⟩, ⟨false, 1791702546198010⟩]⟩,
      some ⟨⟨323781, 327680⟩, ⟨1023, 1024⟩, [⟨false, 81070735540016⟩, ⟨false, 81070735540016⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS07G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ⟨191265893761, 200000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2411138717804451569⟩ ⟨200, 227⟩ ⟨1, 1⟩ ownCap1011BNS07G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011BNS07G0B0_bds ownCap1011BNSl00_a0_eq ownCap1011BNSl00_endN_eq ownCap1011BNSl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 117458968409585429⟩, ⟨false, 117458968409585429⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS07G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS07G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 117458968409585429⟩, ⟨false, 117458968409585429⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS07G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS07G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 117458968409585429⟩, ⟨false, 117458968409585429⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS07G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS07G0B0_low2 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 117458968409585429⟩, ⟨false, 117458968409585429⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS07G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS07G0B0_low3 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 117458968409585429⟩, ⟨false, 117458968409585429⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS07G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS07G0B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 117458968409585429⟩, ⟨false, 117458968409585429⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 (ownCap1011BNS07G0B0.lowPanels))) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS07G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS07G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS07G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS07G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS07G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS07G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS07G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS07G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS07G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS07G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011BNS07G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS07G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011BNS07G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS07G0B0_high6 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 (ownCap1011BNS07G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS07G0B0_high7 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 8 (ownCap1011BNS07G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS07G0B0_high8 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ownCap1011BNS07G0B0.c ⟨⟨false, 2411138717804451569⟩, ⟨false, 2411138717804451569⟩⟩ ⟨⟨false, 1773352297741138492⟩, ⟨false, 1773352297741138492⟩⟩ ⟨⟨false, 11966650985965183⟩, ⟨false, 11966650985965183⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 9 (ownCap1011BNS07G0B0.highPanels))) = [])))))))))))))))))))
    ownCap1011BNS07G0B0_fin

private theorem ownCap1011BNS07G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨113, 100⟩ ⟨227, 200⟩ ⟨12, 5⟩ ⟨191265893761, 200000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2411138717804451569⟩ ownCap1011BNS07G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011BNS07G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011BNS07G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011BNS07G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011BNStrip07_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip07 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011BNStrip07_head ownCap1011BNStrip07_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011BNS07G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011BNS07G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011BNStrip08_dbase :
    computeStripDBaseHi ownCap1011BNStrip08.rhoLo ownCap1011BNStrip08.rhoHi ownCap1011BNStrip08.R
      ownCap1011BNStrip08.bRhoHiHi ownCap1011BNStrip08.bRhoLoHi ownCap1011BNStrip08.sRhoLo = some ⟨false, 2415096475678301771⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNStrip08_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip08 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS08G0_head :
    checkSupportHGroupHeader ⟨57, 50⟩ ownCap1011BNS08G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS08G0B0_bds :
    computeSubcellBounds ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ⟨954762276553, 1000000000000⟩ ⟨false, 2415096475678301771⟩
      ⟨50, 57⟩ ⟨1, 1⟩ ownCap1011BNS08G0B0 =
      some (⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩, ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩, ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩, ⟨⟨false, 119696259536256124⟩, ⟨false, 119696259536256124⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS08G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c
      ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 119696259536256124⟩, ⟨false, 119696259536256124⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS08G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1561609609122663⟩, ⟨false, 77631508774368352⟩), (⟨false, 1692121014804252⟩, ⟨false, 76976775156472648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS08G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c
      ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 119696259536256124⟩, ⟨false, 119696259536256124⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS08G0B0.lowPanels =
      [some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 5327797639507432⟩, ⟨false, 39463208763690123⟩), (⟨false, 5504854787933634⟩, ⟨false, 37378153498258048⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS08G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c
      ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 119696259536256124⟩, ⟨false, 119696259536256124⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS08G0B0.lowPanels =
      [some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 6237850798324399⟩, ⟨false, 15524380445416551⟩), (⟨false, 5908766171320006⟩, ⟨false, 13527949024780253⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS08G0B0_low3 :
    evalSupportLowChunk16 [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c
      ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 119696259536256124⟩, ⟨false, 119696259536256124⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS08G0B0.lowPanels =
      [some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3564609291506986⟩, ⟨false, 4074733707458930⟩), (⟨false, 2959127938376280⟩, ⟨false, 3141357062681736⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS08G0B0_low4 :
    evalSupportLowChunk16 [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c
      ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 119696259536256124⟩, ⟨false, 119696259536256124⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS08G0B0.lowPanels =
      [some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 567621498672468⟩, ⟨false, 380486260604246⟩), (⟨false, 416860287442222⟩, ⟨false, 259007478546125⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS08G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c
      ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS08G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 337944616540601⟩, ⟨false, 197457233692997⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS08G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c
      ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS08G0B0.highPanels =
      [some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 32659347722651⟩, ⟨false, 16620358446748⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS08G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c
      ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS08G0B0.highPanels =
      [some ⟨⟨6651, 10240⟩, ⟨500823, 655360⟩, [⟨false, 992625793418993⟩, ⟨false, 715033492586326⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS08G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c
      ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS08G0B0.highPanels =
      [some ⟨⟨500823, 655360⟩, ⟨105891, 131072⟩, [⟨false, 1578311378682405⟩, ⟨false, 1303714534304492⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS08G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c
      ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS08G0B0.highPanels =
      [some ⟨⟨105891, 131072⟩, ⟨558087, 655360⟩, [⟨false, 2687350786993820⟩, ⟨false, 2393849132815168⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS08G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c
      ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011BNS08G0B0.highPanels =
      [some ⟨⟨558087, 655360⟩, ⟨586719, 655360⟩, [⟨false, 3482701316724718⟩, ⟨false, 3278642497691014⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS08G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c
      ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011BNS08G0B0.highPanels =
      [some ⟨⟨586719, 655360⟩, ⟨615351, 655360⟩, [⟨false, 3293331584288426⟩, ⟨false, 3215985482205956⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS08G0B0_high7 :
    evalSupportHighChunk16 [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c
      ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 ownCap1011BNS08G0B0.highPanels =
      [some ⟨⟨615351, 655360⟩, ⟨643983, 655360⟩, [⟨false, 1885261662838880⟩, ⟨false, 1876433635478879⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS08G0B0_high8 :
    evalSupportHighChunk16 [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c
      ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 8 ownCap1011BNS08G0B0.highPanels =
      [some ⟨⟨643983, 655360⟩, ⟨1023, 1024⟩, [⟨false, 173192031137163⟩, ⟨false, 173192031137163⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS08G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ⟨954762276553, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨50, 57⟩ ⟨1, 1⟩ ownCap1011BNS08G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1561609609122663⟩, ⟨false, 77631508774368352⟩), (⟨false, 1692121014804252⟩, ⟨false, 76976775156472648⟩)]⟩,
      some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 5327797639507432⟩, ⟨false, 39463208763690123⟩), (⟨false, 5504854787933634⟩, ⟨false, 37378153498258048⟩)]⟩,
      some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 6237850798324399⟩, ⟨false, 15524380445416551⟩), (⟨false, 5908766171320006⟩, ⟨false, 13527949024780253⟩)]⟩,
      some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3564609291506986⟩, ⟨false, 4074733707458930⟩), (⟨false, 2959127938376280⟩, ⟨false, 3141357062681736⟩)]⟩,
      some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 567621498672468⟩, ⟨false, 380486260604246⟩), (⟨false, 416860287442222⟩, ⟨false, 259007478546125⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 337944616540601⟩, ⟨false, 197457233692997⟩]⟩,
      some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 32659347722651⟩, ⟨false, 16620358446748⟩]⟩,
      some ⟨⟨6651, 10240⟩, ⟨500823, 655360⟩, [⟨false, 992625793418993⟩, ⟨false, 715033492586326⟩]⟩,
      some ⟨⟨500823, 655360⟩, ⟨105891, 131072⟩, [⟨false, 1578311378682405⟩, ⟨false, 1303714534304492⟩]⟩,
      some ⟨⟨105891, 131072⟩, ⟨558087, 655360⟩, [⟨false, 2687350786993820⟩, ⟨false, 2393849132815168⟩]⟩,
      some ⟨⟨558087, 655360⟩, ⟨586719, 655360⟩, [⟨false, 3482701316724718⟩, ⟨false, 3278642497691014⟩]⟩,
      some ⟨⟨586719, 655360⟩, ⟨615351, 655360⟩, [⟨false, 3293331584288426⟩, ⟨false, 3215985482205956⟩]⟩,
      some ⟨⟨615351, 655360⟩, ⟨643983, 655360⟩, [⟨false, 1885261662838880⟩, ⟨false, 1876433635478879⟩]⟩,
      some ⟨⟨643983, 655360⟩, ⟨1023, 1024⟩, [⟨false, 173192031137163⟩, ⟨false, 173192031137163⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS08G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ⟨954762276553, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2415096475678301771⟩ ⟨50, 57⟩ ⟨1, 1⟩ ownCap1011BNS08G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011BNS08G0B0_bds ownCap1011BNSl00_a0_eq ownCap1011BNSl00_endN_eq ownCap1011BNSl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 119696259536256124⟩, ⟨false, 119696259536256124⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS08G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS08G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 119696259536256124⟩, ⟨false, 119696259536256124⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS08G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS08G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 119696259536256124⟩, ⟨false, 119696259536256124⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS08G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS08G0B0_low2 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 119696259536256124⟩, ⟨false, 119696259536256124⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS08G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS08G0B0_low3 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 119696259536256124⟩, ⟨false, 119696259536256124⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS08G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS08G0B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 119696259536256124⟩, ⟨false, 119696259536256124⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 (ownCap1011BNS08G0B0.lowPanels))) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS08G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS08G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS08G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS08G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS08G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS08G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS08G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS08G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS08G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS08G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011BNS08G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS08G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011BNS08G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS08G0B0_high6 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 (ownCap1011BNS08G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS08G0B0_high7 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 8 (ownCap1011BNS08G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS08G0B0_high8 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ownCap1011BNS08G0B0.c ⟨⟨false, 2415096475678301771⟩, ⟨false, 2415096475678301771⟩⟩ ⟨⟨false, 1796331216005371512⟩, ⟨false, 1796331216005371512⟩⟩ ⟨⟨false, 12426860362758558⟩, ⟨false, 12426860362758558⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 9 (ownCap1011BNS08G0B0.highPanels))) = [])))))))))))))))))))
    ownCap1011BNS08G0B0_fin

private theorem ownCap1011BNS08G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨227, 200⟩ ⟨57, 50⟩ ⟨12, 5⟩ ⟨954762276553, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2415096475678301771⟩ ownCap1011BNS08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011BNS08G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011BNS08G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011BNS08G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011BNStrip08_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip08 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011BNStrip08_head ownCap1011BNStrip08_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011BNS08G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011BNS08G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011BNStrip09_dbase :
    computeStripDBaseHi ownCap1011BNStrip09.rhoLo ownCap1011BNStrip09.rhoHi ownCap1011BNStrip09.R
      ownCap1011BNStrip09.bRhoHiHi ownCap1011BNStrip09.bRhoLoHi ownCap1011BNStrip09.sRhoLo = some ⟨false, 2419058298951679716⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNStrip09_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip09 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS09G0_head :
    checkSupportHGroupHeader ⟨229, 200⟩ ownCap1011BNS09G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS09G0B0_bds :
    computeSubcellBounds ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ⟨953198610473, 1000000000000⟩ ⟨false, 2419058298951679716⟩
      ⟨200, 229⟩ ⟨1, 1⟩ ownCap1011BNS09G0B0 =
      some (⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩, ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩, ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩, ⟨⟨false, 121898303536614450⟩, ⟨false, 121898303536614450⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS09G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c
      ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 121898303536614450⟩, ⟨false, 121898303536614450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS09G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1589793077085664⟩, ⟨false, 77631508774368352⟩), (⟨false, 1722662594394151⟩, ⟨false, 76976775156472648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS09G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c
      ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 121898303536614450⟩, ⟨false, 121898303536614450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS09G0B0.lowPanels =
      [some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 5419007022927822⟩, ⟨false, 39463208763690123⟩), (⟨false, 5599154375871843⟩, ⟨false, 37378153498258048⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS09G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c
      ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 121898303536614450⟩, ⟨false, 121898303536614450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS09G0B0.lowPanels =
      [some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 6336495532968197⟩, ⟨false, 15524380445416551⟩), (⟨false, 6002363031348677⟩, ⟨false, 13527949024780253⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS09G0B0_low3 :
    evalSupportLowChunk16 [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c
      ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 121898303536614450⟩, ⟨false, 121898303536614450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS09G0B0.lowPanels =
      [some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3616733610803659⟩, ⟨false, 4074733707458930⟩), (⟨false, 3002960681695103⟩, ⟨false, 3141357062681736⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS09G0B0_low4 :
    evalSupportLowChunk16 [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c
      ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 121898303536614450⟩, ⟨false, 121898303536614450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS09G0B0.lowPanels =
      [some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 577162426535772⟩, ⟨false, 380486260604246⟩), (⟨false, 424016862969185⟩, ⟨false, 259007478546125⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS09G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c
      ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS09G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 345106521678759⟩, ⟨false, 201839095615231⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS09G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c
      ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS09G0B0.highPanels =
      [some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 34615654558102⟩, ⟨false, 17434651335926⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS09G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c
      ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS09G0B0.highPanels =
      [some ⟨⟨6651, 10240⟩, ⟨500823, 655360⟩, [⟨false, 1042268506234191⟩, ⟨false, 753922398911357⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS09G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c
      ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS09G0B0.highPanels =
      [some ⟨⟨500823, 655360⟩, ⟨105891, 131072⟩, [⟨false, 1632207568000376⟩, ⟨false, 1352664927773158⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS09G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c
      ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS09G0B0.highPanels =
      [some ⟨⟨105891, 131072⟩, ⟨558087, 655360⟩, [⟨false, 2755060975096176⟩, ⟨false, 2460157161099932⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS09G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c
      ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011BNS09G0B0.highPanels =
      [some ⟨⟨558087, 655360⟩, ⟨586719, 655360⟩, [⟨false, 3543657446879704⟩, ⟨false, 3341717530913251⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS09G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c
      ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011BNS09G0B0.highPanels =
      [some ⟨⟨586719, 655360⟩, ⟨615351, 655360⟩, [⟨false, 3328233912717758⟩, ⟨false, 3253440306972233⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS09G0B0_high7 :
    evalSupportHighChunk16 [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c
      ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 ownCap1011BNS09G0B0.highPanels =
      [some ⟨⟨615351, 655360⟩, ⟨643983, 655360⟩, [⟨false, 1893390363685403⟩, ⟨false, 1885324272040816⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS09G0B0_high8 :
    evalSupportHighChunk16 [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c
      ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 8 ownCap1011BNS09G0B0.highPanels =
      [some ⟨⟨643983, 655360⟩, ⟨1023, 1024⟩, [⟨false, 173192031137163⟩, ⟨false, 173192031137163⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS09G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ⟨953198610473, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨200, 229⟩ ⟨1, 1⟩ ownCap1011BNS09G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1589793077085664⟩, ⟨false, 77631508774368352⟩), (⟨false, 1722662594394151⟩, ⟨false, 76976775156472648⟩)]⟩,
      some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 5419007022927822⟩, ⟨false, 39463208763690123⟩), (⟨false, 5599154375871843⟩, ⟨false, 37378153498258048⟩)]⟩,
      some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 6336495532968197⟩, ⟨false, 15524380445416551⟩), (⟨false, 6002363031348677⟩, ⟨false, 13527949024780253⟩)]⟩,
      some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3616733610803659⟩, ⟨false, 4074733707458930⟩), (⟨false, 3002960681695103⟩, ⟨false, 3141357062681736⟩)]⟩,
      some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 577162426535772⟩, ⟨false, 380486260604246⟩), (⟨false, 424016862969185⟩, ⟨false, 259007478546125⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 345106521678759⟩, ⟨false, 201839095615231⟩]⟩,
      some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 34615654558102⟩, ⟨false, 17434651335926⟩]⟩,
      some ⟨⟨6651, 10240⟩, ⟨500823, 655360⟩, [⟨false, 1042268506234191⟩, ⟨false, 753922398911357⟩]⟩,
      some ⟨⟨500823, 655360⟩, ⟨105891, 131072⟩, [⟨false, 1632207568000376⟩, ⟨false, 1352664927773158⟩]⟩,
      some ⟨⟨105891, 131072⟩, ⟨558087, 655360⟩, [⟨false, 2755060975096176⟩, ⟨false, 2460157161099932⟩]⟩,
      some ⟨⟨558087, 655360⟩, ⟨586719, 655360⟩, [⟨false, 3543657446879704⟩, ⟨false, 3341717530913251⟩]⟩,
      some ⟨⟨586719, 655360⟩, ⟨615351, 655360⟩, [⟨false, 3328233912717758⟩, ⟨false, 3253440306972233⟩]⟩,
      some ⟨⟨615351, 655360⟩, ⟨643983, 655360⟩, [⟨false, 1893390363685403⟩, ⟨false, 1885324272040816⟩]⟩,
      some ⟨⟨643983, 655360⟩, ⟨1023, 1024⟩, [⟨false, 173192031137163⟩, ⟨false, 173192031137163⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS09G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ⟨953198610473, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2419058298951679716⟩ ⟨200, 229⟩ ⟨1, 1⟩ ownCap1011BNS09G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011BNS09G0B0_bds ownCap1011BNSl00_a0_eq ownCap1011BNSl00_endN_eq ownCap1011BNSl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 121898303536614450⟩, ⟨false, 121898303536614450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS09G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS09G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 121898303536614450⟩, ⟨false, 121898303536614450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS09G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS09G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 121898303536614450⟩, ⟨false, 121898303536614450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS09G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS09G0B0_low2 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 121898303536614450⟩, ⟨false, 121898303536614450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS09G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS09G0B0_low3 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 121898303536614450⟩, ⟨false, 121898303536614450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS09G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS09G0B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 121898303536614450⟩, ⟨false, 121898303536614450⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 (ownCap1011BNS09G0B0.lowPanels))) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS09G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS09G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS09G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS09G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS09G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS09G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS09G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS09G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS09G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS09G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011BNS09G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS09G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011BNS09G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS09G0B0_high6 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 (ownCap1011BNS09G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS09G0B0_high7 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 8 (ownCap1011BNS09G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS09G0B0_high8 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ownCap1011BNS09G0B0.c ⟨⟨false, 2419058298951679716⟩, ⟨false, 2419058298951679716⟩⟩ ⟨⟨false, 1819310134269604532⟩, ⟨false, 1819310134269604532⟩⟩ ⟨⟨false, 12888298419042556⟩, ⟨false, 12888298419042556⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 9 (ownCap1011BNS09G0B0.highPanels))) = [])))))))))))))))))))
    ownCap1011BNS09G0B0_fin

private theorem ownCap1011BNS09G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨57, 50⟩ ⟨229, 200⟩ ⟨12, 5⟩ ⟨953198610473, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2419058298951679716⟩ ownCap1011BNS09G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011BNS09G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011BNS09G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011BNS09G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011BNStrip09_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip09 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011BNStrip09_head ownCap1011BNStrip09_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011BNS09G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011BNS09G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011BNStrip10_dbase :
    computeStripDBaseHi ownCap1011BNStrip10.rhoLo ownCap1011BNStrip10.rhoHi ownCap1011BNStrip10.R
      ownCap1011BNStrip10.bRhoHiHi ownCap1011BNStrip10.bRhoLoHi ownCap1011BNStrip10.sRhoLo = some ⟨false, 2423024180144430681⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNStrip10_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip10 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS10G0_head :
    checkSupportHGroupHeader ⟨23, 20⟩ ownCap1011BNS10G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS10G0B0_bds :
    computeSubcellBounds ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ⟨951638464077, 1000000000000⟩ ⟨false, 2423024180144430681⟩
      ⟨20, 23⟩ ⟨1, 1⟩ ownCap1011BNS10G0B0 =
      some (⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩, ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩, ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩, ⟨⟨false, 124066983971135508⟩, ⟨false, 124066983971135508⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS10G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c
      ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 124066983971135508⟩, ⟨false, 124066983971135508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS10G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1617559652881039⟩, ⟨false, 77631508774368352⟩), (⟨false, 1752752382136904⟩, ⟨false, 76976775156472648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS10G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c
      ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 124066983971135508⟩, ⟨false, 124066983971135508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS10G0B0.lowPanels =
      [some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 5508964805366868⟩, ⟨false, 39463208763690123⟩), (⟨false, 5692160090542329⟩, ⟨false, 37378153498258048⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS10G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c
      ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 124066983971135508⟩, ⟨false, 124066983971135508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS10G0B0.lowPanels =
      [some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 6433975664895081⟩, ⟨false, 15524380445416551⟩), (⟨false, 6094856350445701⟩, ⟨false, 13527949024780253⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS10G0B0_low3 :
    evalSupportLowChunk16 [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c
      ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 124066983971135508⟩, ⟨false, 124066983971135508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS10G0B0.lowPanels =
      [some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3668658830895980⟩, ⟨false, 4074733707458930⟩), (⟨false, 3046636005954797⟩, ⟨false, 3141357062681736⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS10G0B0_low4 :
    evalSupportLowChunk16 [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c
      ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 124066983971135508⟩, ⟨false, 124066983971135508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS10G0B0.lowPanels =
      [some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 586704064273711⟩, ⟨false, 380486260604246⟩), (⟨false, 431179491323669⟩, ⟨false, 259007478546125⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS10G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c
      ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011BNS10G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 352457520431130⟩, ⟨false, 206337797870954⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS10G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c
      ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011BNS10G0B0.highPanels =
      [some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 37801457330928⟩, ⟨false, 19145809779174⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS10G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c
      ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011BNS10G0B0.highPanels =
      [some ⟨⟨6651, 10240⟩, ⟨500823, 655360⟩, [⟨false, 1093697956096243⟩, ⟨false, 794381650553710⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS10G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c
      ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011BNS10G0B0.highPanels =
      [some ⟨⟨500823, 655360⟩, ⟨105891, 131072⟩, [⟨false, 1687171585908729⟩, ⟨false, 1402749038652526⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS10G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c
      ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011BNS10G0B0.highPanels =
      [some ⟨⟨105891, 131072⟩, ⟨558087, 655360⟩, [⟨false, 2823443156414135⟩, ⟨false, 2527286342346358⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS10G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c
      ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011BNS10G0B0.highPanels =
      [some ⟨⟨558087, 655360⟩, ⟨586719, 655360⟩, [⟨false, 3604568920300836⟩, ⟨false, 3404853326060140⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS10G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c
      ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011BNS10G0B0.highPanels =
      [some ⟨⟨586719, 655360⟩, ⟨615351, 655360⟩, [⟨false, 3362593428262129⟩, ⟨false, 3290350534026988⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS10G0B0_high7 :
    evalSupportHighChunk16 [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c
      ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 ownCap1011BNS10G0B0.highPanels =
      [some ⟨⟨615351, 655360⟩, ⟨643983, 655360⟩, [⟨false, 1901081654525321⟩, ⟨false, 1893740031605135⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS10G0B0_high8 :
    evalSupportHighChunk16 [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c
      ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 8 ownCap1011BNS10G0B0.highPanels =
      [some ⟨⟨643983, 655360⟩, ⟨1023, 1024⟩, [⟨false, 173192031137163⟩, ⟨false, 173192031137163⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011BNS10G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ⟨951638464077, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨20, 23⟩ ⟨1, 1⟩ ownCap1011BNS10G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨793, 10240⟩, [(⟨false, 1617559652881039⟩, ⟨false, 77631508774368352⟩), (⟨false, 1752752382136904⟩, ⟨false, 76976775156472648⟩)]⟩,
      some ⟨⟨793, 10240⟩, ⟨1481, 10240⟩, [(⟨false, 5508964805366868⟩, ⟨false, 39463208763690123⟩), (⟨false, 5692160090542329⟩, ⟨false, 37378153498258048⟩)]⟩,
      some ⟨⟨1481, 10240⟩, ⟨2169, 10240⟩, [(⟨false, 6433975664895081⟩, ⟨false, 15524380445416551⟩), (⟨false, 6094856350445701⟩, ⟨false, 13527949024780253⟩)]⟩,
      some ⟨⟨2169, 10240⟩, ⟨2857, 10240⟩, [(⟨false, 3668658830895980⟩, ⟨false, 4074733707458930⟩), (⟨false, 3046636005954797⟩, ⟨false, 3141357062681736⟩)]⟩,
      some ⟨⟨2857, 10240⟩, ⟨3, 10⟩, [(⟨false, 586704064273711⟩, ⟨false, 380486260604246⟩), (⟨false, 431179491323669⟩, ⟨false, 259007478546125⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨9723, 20480⟩, [⟨false, 352457520431130⟩, ⟨false, 206337797870954⟩]⟩,
      some ⟨⟨9723, 20480⟩, ⟨6651, 10240⟩, [⟨false, 37801457330928⟩, ⟨false, 19145809779174⟩]⟩,
      some ⟨⟨6651, 10240⟩, ⟨500823, 655360⟩, [⟨false, 1093697956096243⟩, ⟨false, 794381650553710⟩]⟩,
      some ⟨⟨500823, 655360⟩, ⟨105891, 131072⟩, [⟨false, 1687171585908729⟩, ⟨false, 1402749038652526⟩]⟩,
      some ⟨⟨105891, 131072⟩, ⟨558087, 655360⟩, [⟨false, 2823443156414135⟩, ⟨false, 2527286342346358⟩]⟩,
      some ⟨⟨558087, 655360⟩, ⟨586719, 655360⟩, [⟨false, 3604568920300836⟩, ⟨false, 3404853326060140⟩]⟩,
      some ⟨⟨586719, 655360⟩, ⟨615351, 655360⟩, [⟨false, 3362593428262129⟩, ⟨false, 3290350534026988⟩]⟩,
      some ⟨⟨615351, 655360⟩, ⟨643983, 655360⟩, [⟨false, 1901081654525321⟩, ⟨false, 1893740031605135⟩]⟩,
      some ⟨⟨643983, 655360⟩, ⟨1023, 1024⟩, [⟨false, 173192031137163⟩, ⟨false, 173192031137163⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011BNS10G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ⟨951638464077, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2423024180144430681⟩ ⟨20, 23⟩ ⟨1, 1⟩ ownCap1011BNS10G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011BNS10G0B0_bds ownCap1011BNSl00_a0_eq ownCap1011BNSl00_endN_eq ownCap1011BNSl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 124066983971135508⟩, ⟨false, 124066983971135508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS10G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS10G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 124066983971135508⟩, ⟨false, 124066983971135508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS10G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS10G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 124066983971135508⟩, ⟨false, 124066983971135508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS10G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS10G0B0_low2 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 124066983971135508⟩, ⟨false, 124066983971135508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS10G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS10G0B0_low3 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 124066983971135508⟩, ⟨false, 124066983971135508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS10G0B0.lowPanels)) (congrArg₂ List.append ownCap1011BNS10G0B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 124066983971135508⟩, ⟨false, 124066983971135508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 (ownCap1011BNS10G0B0.lowPanels))) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011BNS10G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS10G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011BNS10G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS10G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011BNS10G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS10G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011BNS10G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS10G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011BNS10G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS10G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011BNS10G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS10G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011BNS10G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS10G0B0_high6 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 7 (ownCap1011BNS10G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS10G0B0_high7 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 8 (ownCap1011BNS10G0B0.highPanels)) (congrArg₂ List.append ownCap1011BNS10G0B0_high8 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ownCap1011BNS10G0B0.c ⟨⟨false, 2423024180144430681⟩, ⟨false, 2423024180144430681⟩⟩ ⟨⟨false, 1842289052533837551⟩, ⟨false, 1842289052533837551⟩⟩ ⟨⟨false, 13350966609771901⟩, ⟨false, 13350966609771901⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 9 (ownCap1011BNS10G0B0.highPanels))) = [])))))))))))))))))))
    ownCap1011BNS10G0B0_fin

private theorem ownCap1011BNS10G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨229, 200⟩ ⟨23, 20⟩ ⟨12, 5⟩ ⟨951638464077, 1000000000000⟩
      ⟨1, 1024⟩ ⟨519, 1250⟩ ⟨false, 2423024180144430681⟩ ownCap1011BNS10G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011BNS10G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011BNS10G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011BNS10G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011BNStrip10_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨519, 1250⟩ ownCap1011BNStrip10 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011BNStrip10_head ownCap1011BNStrip10_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011BNS10G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011BNS10G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen
