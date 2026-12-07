module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N10To14Data

/-!
# Bounded-Support Prawitz Cover `10 ≤ n ≤ 14` on `[23/20, 71/50]` (`R = 3`) — Kernel Verification (Slice 03)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N10To14Sl03_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Sl03_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Sl03_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Strip11_dbase :
    computeStripDBaseHi supCol3N10To14Strip11.rhoLo supCol3N10To14Strip11.rhoHi supCol3N10To14Strip11.R
      supCol3N10To14Strip11.bRhoHiHi supCol3N10To14Strip11.bRhoLoHi supCol3N10To14Strip11.sRhoLo = some ⟨false, 2490553301336519855⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Strip11_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip11 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S11G0_head :
    checkSupportHGroupHeader ⟨79, 64⟩ supCol3N10To14S11G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S11G0B0_bds :
    computeSubcellBounds ⟨487, 400⟩ ⟨79, 64⟩ ⟨3, 1⟩ ⟨925835639, 1000000000⟩ ⟨false, 2490553301336519855⟩
      ⟨20253, 25000⟩ ⟨1, 1⟩ supCol3N10To14S11G0B0 =
      some (⟨⟨false, 2490553301336519855⟩, ⟨false, 2490553301336519855⟩⟩, ⟨⟨false, 2388194545257040168⟩, ⟨false, 2388194545257040168⟩⟩, ⟨⟨false, 21345381215974684⟩, ⟨false, 21345381215974684⟩⟩, ⟨⟨false, 156874309649248375⟩, ⟨false, 156874309649248375⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S11G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨487, 400⟩ ⟨79, 64⟩ ⟨3, 1⟩ supCol3N10To14S11G0B0.c
      ⟨⟨false, 2490553301336519855⟩, ⟨false, 2490553301336519855⟩⟩ ⟨⟨false, 2388194545257040168⟩, ⟨false, 2388194545257040168⟩⟩ ⟨⟨false, 21345381215974684⟩, ⟨false, 21345381215974684⟩⟩ ⟨⟨false, 156874309649248375⟩, ⟨false, 156874309649248375⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S11G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨511, 2560⟩, [(⟨false, 14372676384167237⟩, ⟨false, 136947348829395994⟩), (⟨false, 14620722673021787⟩, ⟨false, 132596901400455272⟩), (⟨false, 14782316547462717⟩, ⟨false, 128561270426602537⟩), (⟨false, 14874066099854228⟩, ⟨false, 124809720757376967⟩), (⟨false, 14909849244500015⟩, ⟨false, 121315828346293999⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S11G0B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨487, 400⟩ ⟨79, 64⟩ ⟨3, 1⟩ supCol3N10To14S11G0B0.c
      ⟨⟨false, 2490553301336519855⟩, ⟨false, 2490553301336519855⟩⟩ ⟨⟨false, 2388194545257040168⟩, ⟨false, 2388194545257040168⟩⟩ ⟨⟨false, 21345381215974684⟩, ⟨false, 21345381215974684⟩⟩ ⟨⟨false, 156874309649248375⟩, ⟨false, 156874309649248375⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S11G0B0.lowPanels =
      [some ⟨⟨511, 2560⟩, ⟨31, 100⟩, [(⟨false, 8079533069512062⟩, ⟨false, 8466139699731600⟩), (⟨false, 6950853496896404⟩, ⟨false, 6755299251139423⟩), (⟨false, 5961012412684461⟩, ⟨false, 5406220408556339⟩), (⟨false, 5103321077557837⟩, ⟨false, 4338762672858786⟩), (⟨false, 4366419130669728⟩, ⟨false, 3491368821289643⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S11G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨487, 400⟩ ⟨79, 64⟩ ⟨3, 1⟩ supCol3N10To14S11G0B0.c
      ⟨⟨false, 2490553301336519855⟩, ⟨false, 2490553301336519855⟩⟩ ⟨⟨false, 2388194545257040168⟩, ⟨false, 2388194545257040168⟩⟩ ⟨⟨false, 21345381215974684⟩, ⟨false, 21345381215974684⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S11G0B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨83, 128⟩, [⟨false, 977421782422972⟩, ⟨false, 610352700400182⟩, ⟨false, 385427991760091⟩, ⟨false, 245817553320276⟩, ⟨false, 158154925759071⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S11G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨487, 400⟩ ⟨79, 64⟩ ⟨3, 1⟩ supCol3N10To14S11G0B0.c
      ⟨⟨false, 2490553301336519855⟩, ⟨false, 2490553301336519855⟩⟩ ⟨⟨false, 2388194545257040168⟩, ⟨false, 2388194545257040168⟩⟩ ⟨⟨false, 21345381215974684⟩, ⟨false, 21345381215974684⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S11G0B0.highPanels =
      [some ⟨⟨83, 128⟩, ⟨1023, 1024⟩, [⟨false, 11062493478069303⟩, ⟨false, 10009428401333917⟩, ⟨false, 9132977904356092⟩, ⟨false, 8397961568499065⟩, ⟨false, 7771721050871152⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S11G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨487, 400⟩ ⟨79, 64⟩ ⟨3, 1⟩ ⟨925835639, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨20253, 25000⟩ ⟨1, 1⟩ supCol3N10To14S11G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨511, 2560⟩, [(⟨false, 14372676384167237⟩, ⟨false, 136947348829395994⟩), (⟨false, 14620722673021787⟩, ⟨false, 132596901400455272⟩), (⟨false, 14782316547462717⟩, ⟨false, 128561270426602537⟩), (⟨false, 14874066099854228⟩, ⟨false, 124809720757376967⟩), (⟨false, 14909849244500015⟩, ⟨false, 121315828346293999⟩)]⟩,
      some ⟨⟨511, 2560⟩, ⟨31, 100⟩, [(⟨false, 8079533069512062⟩, ⟨false, 8466139699731600⟩), (⟨false, 6950853496896404⟩, ⟨false, 6755299251139423⟩), (⟨false, 5961012412684461⟩, ⟨false, 5406220408556339⟩), (⟨false, 5103321077557837⟩, ⟨false, 4338762672858786⟩), (⟨false, 4366419130669728⟩, ⟨false, 3491368821289643⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨83, 128⟩, [⟨false, 977421782422972⟩, ⟨false, 610352700400182⟩, ⟨false, 385427991760091⟩, ⟨false, 245817553320276⟩, ⟨false, 158154925759071⟩]⟩,
      some ⟨⟨83, 128⟩, ⟨1023, 1024⟩, [⟨false, 11062493478069303⟩, ⟨false, 10009428401333917⟩, ⟨false, 9132977904356092⟩, ⟨false, 8397961568499065⟩, ⟨false, 7771721050871152⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S11G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨487, 400⟩ ⟨79, 64⟩ ⟨3, 1⟩ ⟨925835639, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2490553301336519855⟩ ⟨20253, 25000⟩ ⟨1, 1⟩ supCol3N10To14S11G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N10To14S11G0B0_bds supCol3N10To14Sl03_a0_eq supCol3N10To14Sl03_endN_eq supCol3N10To14Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨487, 400⟩ ⟨79, 64⟩ ⟨3, 1⟩ supCol3N10To14S11G0B0.c ⟨⟨false, 2490553301336519855⟩, ⟨false, 2490553301336519855⟩⟩ ⟨⟨false, 2388194545257040168⟩, ⟨false, 2388194545257040168⟩⟩ ⟨⟨false, 21345381215974684⟩, ⟨false, 21345381215974684⟩⟩ ⟨⟨false, 156874309649248375⟩, ⟨false, 156874309649248375⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S11G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S11G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨487, 400⟩ ⟨79, 64⟩ ⟨3, 1⟩ supCol3N10To14S11G0B0.c ⟨⟨false, 2490553301336519855⟩, ⟨false, 2490553301336519855⟩⟩ ⟨⟨false, 2388194545257040168⟩, ⟨false, 2388194545257040168⟩⟩ ⟨⟨false, 21345381215974684⟩, ⟨false, 21345381215974684⟩⟩ ⟨⟨false, 156874309649248375⟩, ⟨false, 156874309649248375⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S11G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S11G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨487, 400⟩ ⟨79, 64⟩ ⟨3, 1⟩ supCol3N10To14S11G0B0.c ⟨⟨false, 2490553301336519855⟩, ⟨false, 2490553301336519855⟩⟩ ⟨⟨false, 2388194545257040168⟩, ⟨false, 2388194545257040168⟩⟩ ⟨⟨false, 21345381215974684⟩, ⟨false, 21345381215974684⟩⟩ ⟨⟨false, 156874309649248375⟩, ⟨false, 156874309649248375⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N10To14S11G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨487, 400⟩ ⟨79, 64⟩ ⟨3, 1⟩ supCol3N10To14S11G0B0.c ⟨⟨false, 2490553301336519855⟩, ⟨false, 2490553301336519855⟩⟩ ⟨⟨false, 2388194545257040168⟩, ⟨false, 2388194545257040168⟩⟩ ⟨⟨false, 21345381215974684⟩, ⟨false, 21345381215974684⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S11G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S11G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨487, 400⟩ ⟨79, 64⟩ ⟨3, 1⟩ supCol3N10To14S11G0B0.c ⟨⟨false, 2490553301336519855⟩, ⟨false, 2490553301336519855⟩⟩ ⟨⟨false, 2388194545257040168⟩, ⟨false, 2388194545257040168⟩⟩ ⟨⟨false, 21345381215974684⟩, ⟨false, 21345381215974684⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S11G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S11G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨487, 400⟩ ⟨79, 64⟩ ⟨3, 1⟩ supCol3N10To14S11G0B0.c ⟨⟨false, 2490553301336519855⟩, ⟨false, 2490553301336519855⟩⟩ ⟨⟨false, 2388194545257040168⟩, ⟨false, 2388194545257040168⟩⟩ ⟨⟨false, 21345381215974684⟩, ⟨false, 21345381215974684⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N10To14S11G0B0.highPanels))) = []))))))
    supCol3N10To14S11G0B0_fin

private theorem supCol3N10To14S11G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨487, 400⟩ ⟨79, 64⟩ ⟨3, 1⟩ ⟨925835639, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2490553301336519855⟩ supCol3N10To14S11G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N10To14S11G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N10To14S11G0B0] at hsc
  cases hsc with
  | head => exact supCol3N10To14S11G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N10To14Strip11_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip11 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N10To14Strip11_head supCol3N10To14Strip11_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N10To14S11G0] at hgrp
  cases hgrp with
  | head => exact supCol3N10To14S11G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N10To14Strip12_dbase :
    computeStripDBaseHi supCol3N10To14Strip12.rhoLo supCol3N10To14Strip12.rhoHi supCol3N10To14Strip12.R
      supCol3N10To14Strip12.bRhoHiHi supCol3N10To14Strip12.bRhoLoHi supCol3N10To14Strip12.sRhoLo = some ⟨false, 2504194342302242265⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Strip12_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip12 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S12G0_head :
    checkSupportHGroupHeader ⟨1001, 800⟩ supCol3N10To14S12G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S12G0B0_bds :
    computeSubcellBounds ⟨79, 64⟩ ⟨1001, 800⟩ ⟨3, 1⟩ ⟨230198089, 250000000⟩ ⟨false, 2504194342302242265⟩
      ⟨999, 1250⟩ ⟨1, 1⟩ supCol3N10To14S12G0B0 =
      some (⟨⟨false, 2504194342302242265⟩, ⟨false, 2504194342302242265⟩⟩, ⟨⟨false, 2477134204183854079⟩, ⟨false, 2477134204183854079⟩⟩, ⟨⟨false, 22986948947064911⟩, ⟨false, 22986948947064911⟩⟩, ⟨⟨false, 162794802639306806⟩, ⟨false, 162794802639306806⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S12G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨79, 64⟩ ⟨1001, 800⟩ ⟨3, 1⟩ supCol3N10To14S12G0B0.c
      ⟨⟨false, 2504194342302242265⟩, ⟨false, 2504194342302242265⟩⟩ ⟨⟨false, 2477134204183854079⟩, ⟨false, 2477134204183854079⟩⟩ ⟨⟨false, 22986948947064911⟩, ⟨false, 22986948947064911⟩⟩ ⟨⟨false, 162794802639306806⟩, ⟨false, 162794802639306806⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S12G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5581, 25600⟩, [(⟨false, 16768100559406643⟩, ⟨false, 140787255251392802⟩), (⟨false, 16893439186909568⟩, ⟨false, 135972161687050480⟩), (⟨false, 16930182624223079⟩, ⟨false, 131543275781041961⟩), (⟨false, 16898863713418671⟩, ⟨false, 127459028662210965⟩), (⟨false, 16816578165631267⟩, ⟨false, 123683168106304040⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S12G0B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨79, 64⟩ ⟨1001, 800⟩ ⟨3, 1⟩ supCol3N10To14S12G0B0.c
      ⟨⟨false, 2504194342302242265⟩, ⟨false, 2504194342302242265⟩⟩ ⟨⟨false, 2477134204183854079⟩, ⟨false, 2477134204183854079⟩⟩ ⟨⟨false, 22986948947064911⟩, ⟨false, 22986948947064911⟩⟩ ⟨⟨false, 162794802639306806⟩, ⟨false, 162794802639306806⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S12G0B0.lowPanels =
      [some ⟨⟨5581, 25600⟩, ⟨31, 100⟩, [(⟨false, 6599299806110827⟩, ⟨false, 5798150469045050⟩), (⟨false, 5592915033277155⟩, ⟨false, 4522241742469109⟩), (⟨false, 4719686774574465⟩, ⟨false, 3535762981991194⟩), (⟨false, 3970993952618088⟩, ⟨false, 2770967357761471⟩), (⟨false, 3335034945444769⟩, ⟨false, 2176468670715584⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S12G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨79, 64⟩ ⟨1001, 800⟩ ⟨3, 1⟩ supCol3N10To14S12G0B0.c
      ⟨⟨false, 2504194342302242265⟩, ⟨false, 2504194342302242265⟩⟩ ⟨⟨false, 2477134204183854079⟩, ⟨false, 2477134204183854079⟩⟩ ⟨⟨false, 22986948947064911⟩, ⟨false, 22986948947064911⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S12G0B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨335, 512⟩, [⟨false, 1483428875528518⟩, ⟨false, 971948936646009⟩, ⟨false, 644601223124862⟩, ⟨false, 432012025060784⟩, ⟨false, 292138096399389⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S12G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨79, 64⟩ ⟨1001, 800⟩ ⟨3, 1⟩ supCol3N10To14S12G0B0.c
      ⟨⟨false, 2504194342302242265⟩, ⟨false, 2504194342302242265⟩⟩ ⟨⟨false, 2477134204183854079⟩, ⟨false, 2477134204183854079⟩⟩ ⟨⟨false, 22986948947064911⟩, ⟨false, 22986948947064911⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S12G0B0.highPanels =
      [some ⟨⟨335, 512⟩, ⟨1023, 1024⟩, [⟨false, 10821149663808586⟩, ⟨false, 9770072715355912⟩, ⟨false, 8895108802022121⟩, ⟨false, 8161795038975729⟩, ⟨false, 7537329862640148⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S12G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨79, 64⟩ ⟨1001, 800⟩ ⟨3, 1⟩ ⟨230198089, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨999, 1250⟩ ⟨1, 1⟩ supCol3N10To14S12G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5581, 25600⟩, [(⟨false, 16768100559406643⟩, ⟨false, 140787255251392802⟩), (⟨false, 16893439186909568⟩, ⟨false, 135972161687050480⟩), (⟨false, 16930182624223079⟩, ⟨false, 131543275781041961⟩), (⟨false, 16898863713418671⟩, ⟨false, 127459028662210965⟩), (⟨false, 16816578165631267⟩, ⟨false, 123683168106304040⟩)]⟩,
      some ⟨⟨5581, 25600⟩, ⟨31, 100⟩, [(⟨false, 6599299806110827⟩, ⟨false, 5798150469045050⟩), (⟨false, 5592915033277155⟩, ⟨false, 4522241742469109⟩), (⟨false, 4719686774574465⟩, ⟨false, 3535762981991194⟩), (⟨false, 3970993952618088⟩, ⟨false, 2770967357761471⟩), (⟨false, 3335034945444769⟩, ⟨false, 2176468670715584⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨335, 512⟩, [⟨false, 1483428875528518⟩, ⟨false, 971948936646009⟩, ⟨false, 644601223124862⟩, ⟨false, 432012025060784⟩, ⟨false, 292138096399389⟩]⟩,
      some ⟨⟨335, 512⟩, ⟨1023, 1024⟩, [⟨false, 10821149663808586⟩, ⟨false, 9770072715355912⟩, ⟨false, 8895108802022121⟩, ⟨false, 8161795038975729⟩, ⟨false, 7537329862640148⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S12G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨79, 64⟩ ⟨1001, 800⟩ ⟨3, 1⟩ ⟨230198089, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2504194342302242265⟩ ⟨999, 1250⟩ ⟨1, 1⟩ supCol3N10To14S12G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N10To14S12G0B0_bds supCol3N10To14Sl03_a0_eq supCol3N10To14Sl03_endN_eq supCol3N10To14Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨79, 64⟩ ⟨1001, 800⟩ ⟨3, 1⟩ supCol3N10To14S12G0B0.c ⟨⟨false, 2504194342302242265⟩, ⟨false, 2504194342302242265⟩⟩ ⟨⟨false, 2477134204183854079⟩, ⟨false, 2477134204183854079⟩⟩ ⟨⟨false, 22986948947064911⟩, ⟨false, 22986948947064911⟩⟩ ⟨⟨false, 162794802639306806⟩, ⟨false, 162794802639306806⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S12G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S12G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨79, 64⟩ ⟨1001, 800⟩ ⟨3, 1⟩ supCol3N10To14S12G0B0.c ⟨⟨false, 2504194342302242265⟩, ⟨false, 2504194342302242265⟩⟩ ⟨⟨false, 2477134204183854079⟩, ⟨false, 2477134204183854079⟩⟩ ⟨⟨false, 22986948947064911⟩, ⟨false, 22986948947064911⟩⟩ ⟨⟨false, 162794802639306806⟩, ⟨false, 162794802639306806⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S12G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S12G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨79, 64⟩ ⟨1001, 800⟩ ⟨3, 1⟩ supCol3N10To14S12G0B0.c ⟨⟨false, 2504194342302242265⟩, ⟨false, 2504194342302242265⟩⟩ ⟨⟨false, 2477134204183854079⟩, ⟨false, 2477134204183854079⟩⟩ ⟨⟨false, 22986948947064911⟩, ⟨false, 22986948947064911⟩⟩ ⟨⟨false, 162794802639306806⟩, ⟨false, 162794802639306806⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N10To14S12G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨79, 64⟩ ⟨1001, 800⟩ ⟨3, 1⟩ supCol3N10To14S12G0B0.c ⟨⟨false, 2504194342302242265⟩, ⟨false, 2504194342302242265⟩⟩ ⟨⟨false, 2477134204183854079⟩, ⟨false, 2477134204183854079⟩⟩ ⟨⟨false, 22986948947064911⟩, ⟨false, 22986948947064911⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S12G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S12G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨79, 64⟩ ⟨1001, 800⟩ ⟨3, 1⟩ supCol3N10To14S12G0B0.c ⟨⟨false, 2504194342302242265⟩, ⟨false, 2504194342302242265⟩⟩ ⟨⟨false, 2477134204183854079⟩, ⟨false, 2477134204183854079⟩⟩ ⟨⟨false, 22986948947064911⟩, ⟨false, 22986948947064911⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S12G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S12G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨79, 64⟩ ⟨1001, 800⟩ ⟨3, 1⟩ supCol3N10To14S12G0B0.c ⟨⟨false, 2504194342302242265⟩, ⟨false, 2504194342302242265⟩⟩ ⟨⟨false, 2477134204183854079⟩, ⟨false, 2477134204183854079⟩⟩ ⟨⟨false, 22986948947064911⟩, ⟨false, 22986948947064911⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N10To14S12G0B0.highPanels))) = []))))))
    supCol3N10To14S12G0B0_fin

private theorem supCol3N10To14S12G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨79, 64⟩ ⟨1001, 800⟩ ⟨3, 1⟩ ⟨230198089, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2504194342302242265⟩ supCol3N10To14S12G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N10To14S12G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N10To14S12G0B0] at hsc
  cases hsc with
  | head => exact supCol3N10To14S12G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N10To14Strip12_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip12 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N10To14Strip12_head supCol3N10To14Strip12_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N10To14S12G0] at hgrp
  cases hgrp with
  | head => exact supCol3N10To14S12G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N10To14Strip13_dbase :
    computeStripDBaseHi supCol3N10To14Strip13.rhoLo supCol3N10To14Strip13.rhoHi supCol3N10To14Strip13.R
      supCol3N10To14Strip13.bRhoHiHi supCol3N10To14Strip13.bRhoLoHi supCol3N10To14Strip13.sRhoLo = some ⟨false, 2531609296131250015⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Strip13_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip13 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S13G0_head :
    checkSupportHGroupHeader ⟨257, 200⟩ supCol3N10To14S13G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S13G0B0_bds :
    computeSubcellBounds ⟨1001, 800⟩ ⟨257, 200⟩ ⟨3, 1⟩ ⟨455410519, 500000000⟩ ⟨false, 2531609296131250015⟩
      ⟨77821, 100000⟩ ⟨1, 1⟩ supCol3N10To14S13G0B0 =
      some (⟨⟨false, 2531609296131250015⟩, ⟨false, 2531609296131250015⟩⟩, ⟨⟨false, 2655013522037481901⟩, ⟨false, 2655013522037481901⟩⟩, ⟨⟨false, 26313192727348411⟩, ⟨false, 26313192727348411⟩⟩, ⟨⟨false, 174175330486910441⟩, ⟨false, 174175330486910441⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S13G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1001, 800⟩ ⟨257, 200⟩ ⟨3, 1⟩ supCol3N10To14S13G0B0.c
      ⟨⟨false, 2531609296131250015⟩, ⟨false, 2531609296131250015⟩⟩ ⟨⟨false, 2655013522037481901⟩, ⟨false, 2655013522037481901⟩⟩ ⟨⟨false, 26313192727348411⟩, ⟨false, 26313192727348411⟩⟩ ⟨⟨false, 174175330486910441⟩, ⟨false, 174175330486910441⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S13G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨511, 2560⟩, [(⟨false, 15673532901294936⟩, ⟨false, 137741818190571702⟩), (⟨false, 15962853005534934⟩, ⟨false, 133407507691700270⟩), (⟨false, 16158326724945537⟩, ⟨false, 129382701095263084⟩), (⟨false, 16277278600042452⟩, ⟨false, 125638099921488124⟩), (⟨false, 16334727567546924⟩, ⟨false, 122147756006396306⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S13G0B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1001, 800⟩ ⟨257, 200⟩ ⟨3, 1⟩ supCol3N10To14S13G0B0.c
      ⟨⟨false, 2531609296131250015⟩, ⟨false, 2531609296131250015⟩⟩ ⟨⟨false, 2655013522037481901⟩, ⟨false, 2655013522037481901⟩⟩ ⟨⟨false, 26313192727348411⟩, ⟨false, 26313192727348411⟩⟩ ⟨⟨false, 174175330486910441⟩, ⟨false, 174175330486910441⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S13G0B0.lowPanels =
      [some ⟨⟨511, 2560⟩, ⟨31, 100⟩, [(⟨false, 8942876624727958⟩, ⟨false, 8801902040431004⟩), (⟨false, 7705961374931564⟩, ⟨false, 7045199645961906⟩), (⟨false, 6609439056050568⟩, ⟨false, 5655168726373945⟩), (⟨false, 5649481071934982⟩, ⟨false, 4551634082812624⟩), (⟨false, 4816807440652627⟩, ⟨false, 3672773135611008⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S13G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1001, 800⟩ ⟨257, 200⟩ ⟨3, 1⟩ supCol3N10To14S13G0B0.c
      ⟨⟨false, 2531609296131250015⟩, ⟨false, 2531609296131250015⟩⟩ ⟨⟨false, 2655013522037481901⟩, ⟨false, 2655013522037481901⟩⟩ ⟨⟨false, 26313192727348411⟩, ⟨false, 26313192727348411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S13G0B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨3015, 4096⟩, [⟨false, 1882558461532114⟩, ⟨false, 1252078964825775⟩, ⟨false, 844443287073953⟩, ⟨false, 576786715521611⟩, ⟨false, 398508966912110⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S13G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1001, 800⟩ ⟨257, 200⟩ ⟨3, 1⟩ supCol3N10To14S13G0B0.c
      ⟨⟨false, 2531609296131250015⟩, ⟨false, 2531609296131250015⟩⟩ ⟨⟨false, 2655013522037481901⟩, ⟨false, 2655013522037481901⟩⟩ ⟨⟨false, 26313192727348411⟩, ⟨false, 26313192727348411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S13G0B0.highPanels =
      [some ⟨⟨3015, 4096⟩, ⟨1023, 1024⟩, [⟨false, 11828501081529473⟩, ⟨false, 10841456728569250⟩, ⟨false, 9987948949612107⟩, ⟨false, 9246717636152356⟩, ⟨false, 8601574903009310⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S13G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨1001, 800⟩ ⟨257, 200⟩ ⟨3, 1⟩ ⟨455410519, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨77821, 100000⟩ ⟨1, 1⟩ supCol3N10To14S13G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨511, 2560⟩, [(⟨false, 15673532901294936⟩, ⟨false, 137741818190571702⟩), (⟨false, 15962853005534934⟩, ⟨false, 133407507691700270⟩), (⟨false, 16158326724945537⟩, ⟨false, 129382701095263084⟩), (⟨false, 16277278600042452⟩, ⟨false, 125638099921488124⟩), (⟨false, 16334727567546924⟩, ⟨false, 122147756006396306⟩)]⟩,
      some ⟨⟨511, 2560⟩, ⟨31, 100⟩, [(⟨false, 8942876624727958⟩, ⟨false, 8801902040431004⟩), (⟨false, 7705961374931564⟩, ⟨false, 7045199645961906⟩), (⟨false, 6609439056050568⟩, ⟨false, 5655168726373945⟩), (⟨false, 5649481071934982⟩, ⟨false, 4551634082812624⟩), (⟨false, 4816807440652627⟩, ⟨false, 3672773135611008⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨3015, 4096⟩, [⟨false, 1882558461532114⟩, ⟨false, 1252078964825775⟩, ⟨false, 844443287073953⟩, ⟨false, 576786715521611⟩, ⟨false, 398508966912110⟩]⟩,
      some ⟨⟨3015, 4096⟩, ⟨1023, 1024⟩, [⟨false, 11828501081529473⟩, ⟨false, 10841456728569250⟩, ⟨false, 9987948949612107⟩, ⟨false, 9246717636152356⟩, ⟨false, 8601574903009310⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S13G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨1001, 800⟩ ⟨257, 200⟩ ⟨3, 1⟩ ⟨455410519, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2531609296131250015⟩ ⟨77821, 100000⟩ ⟨1, 1⟩ supCol3N10To14S13G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N10To14S13G0B0_bds supCol3N10To14Sl03_a0_eq supCol3N10To14Sl03_endN_eq supCol3N10To14Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1001, 800⟩ ⟨257, 200⟩ ⟨3, 1⟩ supCol3N10To14S13G0B0.c ⟨⟨false, 2531609296131250015⟩, ⟨false, 2531609296131250015⟩⟩ ⟨⟨false, 2655013522037481901⟩, ⟨false, 2655013522037481901⟩⟩ ⟨⟨false, 26313192727348411⟩, ⟨false, 26313192727348411⟩⟩ ⟨⟨false, 174175330486910441⟩, ⟨false, 174175330486910441⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S13G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S13G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1001, 800⟩ ⟨257, 200⟩ ⟨3, 1⟩ supCol3N10To14S13G0B0.c ⟨⟨false, 2531609296131250015⟩, ⟨false, 2531609296131250015⟩⟩ ⟨⟨false, 2655013522037481901⟩, ⟨false, 2655013522037481901⟩⟩ ⟨⟨false, 26313192727348411⟩, ⟨false, 26313192727348411⟩⟩ ⟨⟨false, 174175330486910441⟩, ⟨false, 174175330486910441⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S13G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S13G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨1001, 800⟩ ⟨257, 200⟩ ⟨3, 1⟩ supCol3N10To14S13G0B0.c ⟨⟨false, 2531609296131250015⟩, ⟨false, 2531609296131250015⟩⟩ ⟨⟨false, 2655013522037481901⟩, ⟨false, 2655013522037481901⟩⟩ ⟨⟨false, 26313192727348411⟩, ⟨false, 26313192727348411⟩⟩ ⟨⟨false, 174175330486910441⟩, ⟨false, 174175330486910441⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N10To14S13G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1001, 800⟩ ⟨257, 200⟩ ⟨3, 1⟩ supCol3N10To14S13G0B0.c ⟨⟨false, 2531609296131250015⟩, ⟨false, 2531609296131250015⟩⟩ ⟨⟨false, 2655013522037481901⟩, ⟨false, 2655013522037481901⟩⟩ ⟨⟨false, 26313192727348411⟩, ⟨false, 26313192727348411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S13G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S13G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1001, 800⟩ ⟨257, 200⟩ ⟨3, 1⟩ supCol3N10To14S13G0B0.c ⟨⟨false, 2531609296131250015⟩, ⟨false, 2531609296131250015⟩⟩ ⟨⟨false, 2655013522037481901⟩, ⟨false, 2655013522037481901⟩⟩ ⟨⟨false, 26313192727348411⟩, ⟨false, 26313192727348411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S13G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S13G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨1001, 800⟩ ⟨257, 200⟩ ⟨3, 1⟩ supCol3N10To14S13G0B0.c ⟨⟨false, 2531609296131250015⟩, ⟨false, 2531609296131250015⟩⟩ ⟨⟨false, 2655013522037481901⟩, ⟨false, 2655013522037481901⟩⟩ ⟨⟨false, 26313192727348411⟩, ⟨false, 26313192727348411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N10To14S13G0B0.highPanels))) = []))))))
    supCol3N10To14S13G0B0_fin

private theorem supCol3N10To14S13G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨1001, 800⟩ ⟨257, 200⟩ ⟨3, 1⟩ ⟨455410519, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2531609296131250015⟩ supCol3N10To14S13G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N10To14S13G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N10To14S13G0B0] at hsc
  cases hsc with
  | head => exact supCol3N10To14S13G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N10To14Strip13_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip13 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N10To14Strip13_head supCol3N10To14Strip13_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N10To14S13G0] at hgrp
  cases hgrp with
  | head => exact supCol3N10To14S13G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N10To14Strip14_dbase :
    computeStripDBaseHi supCol3N10To14Strip14.rhoLo supCol3N10To14Strip14.rhoHi supCol3N10To14Strip14.R
      supCol3N10To14Strip14.bRhoHiHi supCol3N10To14Strip14.bRhoLoHi supCol3N10To14Strip14.sRhoLo = some ⟨false, 2559199450217940829⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Strip14_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip14 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S14G0_head :
    checkSupportHGroupHeader ⟨211, 160⟩ supCol3N10To14S14G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S14G0B0_bds :
    computeSubcellBounds ⟨257, 200⟩ ⟨211, 160⟩ ⟨3, 1⟩ ⟨450500841, 500000000⟩ ⟨false, 2559199450217940829⟩
      ⟨75829, 100000⟩ ⟨1, 1⟩ supCol3N10To14S14G0B0 =
      some (⟨⟨false, 2559199450217940829⟩, ⟨false, 2559199450217940829⟩⟩, ⟨⟨false, 2832892839891109718⟩, ⟨false, 2832892839891109718⟩⟩, ⟨⟨false, 29697257368706625⟩, ⟨false, 29697257368706625⟩⟩, ⟨⟨false, 185036771070579416⟩, ⟨false, 185036771070579416⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S14G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨257, 200⟩ ⟨211, 160⟩ ⟨3, 1⟩ supCol3N10To14S14G0B0.c
      ⟨⟨false, 2559199450217940829⟩, ⟨false, 2559199450217940829⟩⟩ ⟨⟨false, 2832892839891109718⟩, ⟨false, 2832892839891109718⟩⟩ ⟨⟨false, 29697257368706625⟩, ⟨false, 29697257368706625⟩⟩ ⟨⟨false, 185036771070579416⟩, ⟨false, 185036771070579416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S14G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3497, 12800⟩, [(⟨false, 24794795787887082⟩, ⟨false, 146654059001211167⟩), (⟨false, 24312409687838596⟩, ⟨false, 140865467102939896⟩), (⟨false, 23781766652856444⟩, ⟨false, 135659881866271224⟩), (⟨false, 23231393577393552⟩, ⟨false, 130954897763771664⟩), (⟨false, 22680076161886436⟩, ⟨false, 126681480812815553⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S14G0B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨257, 200⟩ ⟨211, 160⟩ ⟨3, 1⟩ supCol3N10To14S14G0B0.c
      ⟨⟨false, 2559199450217940829⟩, ⟨false, 2559199450217940829⟩⟩ ⟨⟨false, 2832892839891109718⟩, ⟨false, 2832892839891109718⟩⟩ ⟨⟨false, 29697257368706625⟩, ⟨false, 29697257368706625⟩⟩ ⟨⟨false, 185036771070579416⟩, ⟨false, 185036771070579416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S14G0B0.lowPanels =
      [some ⟨⟨3497, 12800⟩, ⟨31, 100⟩, [(⟨false, 2343837563832484⟩, ⟨false, 1183621044812337⟩), (⟨false, 1888992482817559⟩, ⟨false, 858862720398480⟩), (⟨false, 1515447179574894⟩, ⟨false, 624358388844844⟩), (⟨false, 1212154352749989⟩, ⟨false, 454766380526335⟩), (⟨false, 967922092892735⟩, ⟨false, 331916803229854⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S14G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨257, 200⟩ ⟨211, 160⟩ ⟨3, 1⟩ supCol3N10To14S14G0B0.c
      ⟨⟨false, 2559199450217940829⟩, ⟨false, 2559199450217940829⟩⟩ ⟨⟨false, 2832892839891109718⟩, ⟨false, 2832892839891109718⟩⟩ ⟨⟨false, 29697257368706625⟩, ⟨false, 29697257368706625⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S14G0B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨5713, 8192⟩, [⟨false, 2033271432672146⟩, ⟨false, 1381863811811403⟩, ⟨false, 956730634551598⟩, ⟨false, 673742948903790⟩, ⟨false, 481723380250534⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S14G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨257, 200⟩ ⟨211, 160⟩ ⟨3, 1⟩ supCol3N10To14S14G0B0.c
      ⟨⟨false, 2559199450217940829⟩, ⟨false, 2559199450217940829⟩⟩ ⟨⟨false, 2832892839891109718⟩, ⟨false, 2832892839891109718⟩⟩ ⟨⟨false, 29697257368706625⟩, ⟨false, 29697257368706625⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S14G0B0.highPanels =
      [some ⟨⟨5713, 8192⟩, ⟨1023, 1024⟩, [⟨false, 12816944635878569⟩, ⟨false, 11708576188364117⟩, ⟨false, 10767098989244876⟩, ⟨false, 9960387271988657⟩, ⟨false, 9265570797101600⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S14G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨257, 200⟩ ⟨211, 160⟩ ⟨3, 1⟩ ⟨450500841, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨75829, 100000⟩ ⟨1, 1⟩ supCol3N10To14S14G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨3497, 12800⟩, [(⟨false, 24794795787887082⟩, ⟨false, 146654059001211167⟩), (⟨false, 24312409687838596⟩, ⟨false, 140865467102939896⟩), (⟨false, 23781766652856444⟩, ⟨false, 135659881866271224⟩), (⟨false, 23231393577393552⟩, ⟨false, 130954897763771664⟩), (⟨false, 22680076161886436⟩, ⟨false, 126681480812815553⟩)]⟩,
      some ⟨⟨3497, 12800⟩, ⟨31, 100⟩, [(⟨false, 2343837563832484⟩, ⟨false, 1183621044812337⟩), (⟨false, 1888992482817559⟩, ⟨false, 858862720398480⟩), (⟨false, 1515447179574894⟩, ⟨false, 624358388844844⟩), (⟨false, 1212154352749989⟩, ⟨false, 454766380526335⟩), (⟨false, 967922092892735⟩, ⟨false, 331916803229854⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨5713, 8192⟩, [⟨false, 2033271432672146⟩, ⟨false, 1381863811811403⟩, ⟨false, 956730634551598⟩, ⟨false, 673742948903790⟩, ⟨false, 481723380250534⟩]⟩,
      some ⟨⟨5713, 8192⟩, ⟨1023, 1024⟩, [⟨false, 12816944635878569⟩, ⟨false, 11708576188364117⟩, ⟨false, 10767098989244876⟩, ⟨false, 9960387271988657⟩, ⟨false, 9265570797101600⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S14G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨257, 200⟩ ⟨211, 160⟩ ⟨3, 1⟩ ⟨450500841, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2559199450217940829⟩ ⟨75829, 100000⟩ ⟨1, 1⟩ supCol3N10To14S14G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N10To14S14G0B0_bds supCol3N10To14Sl03_a0_eq supCol3N10To14Sl03_endN_eq supCol3N10To14Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨257, 200⟩ ⟨211, 160⟩ ⟨3, 1⟩ supCol3N10To14S14G0B0.c ⟨⟨false, 2559199450217940829⟩, ⟨false, 2559199450217940829⟩⟩ ⟨⟨false, 2832892839891109718⟩, ⟨false, 2832892839891109718⟩⟩ ⟨⟨false, 29697257368706625⟩, ⟨false, 29697257368706625⟩⟩ ⟨⟨false, 185036771070579416⟩, ⟨false, 185036771070579416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S14G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S14G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨257, 200⟩ ⟨211, 160⟩ ⟨3, 1⟩ supCol3N10To14S14G0B0.c ⟨⟨false, 2559199450217940829⟩, ⟨false, 2559199450217940829⟩⟩ ⟨⟨false, 2832892839891109718⟩, ⟨false, 2832892839891109718⟩⟩ ⟨⟨false, 29697257368706625⟩, ⟨false, 29697257368706625⟩⟩ ⟨⟨false, 185036771070579416⟩, ⟨false, 185036771070579416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S14G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S14G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨257, 200⟩ ⟨211, 160⟩ ⟨3, 1⟩ supCol3N10To14S14G0B0.c ⟨⟨false, 2559199450217940829⟩, ⟨false, 2559199450217940829⟩⟩ ⟨⟨false, 2832892839891109718⟩, ⟨false, 2832892839891109718⟩⟩ ⟨⟨false, 29697257368706625⟩, ⟨false, 29697257368706625⟩⟩ ⟨⟨false, 185036771070579416⟩, ⟨false, 185036771070579416⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N10To14S14G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨257, 200⟩ ⟨211, 160⟩ ⟨3, 1⟩ supCol3N10To14S14G0B0.c ⟨⟨false, 2559199450217940829⟩, ⟨false, 2559199450217940829⟩⟩ ⟨⟨false, 2832892839891109718⟩, ⟨false, 2832892839891109718⟩⟩ ⟨⟨false, 29697257368706625⟩, ⟨false, 29697257368706625⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S14G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S14G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨257, 200⟩ ⟨211, 160⟩ ⟨3, 1⟩ supCol3N10To14S14G0B0.c ⟨⟨false, 2559199450217940829⟩, ⟨false, 2559199450217940829⟩⟩ ⟨⟨false, 2832892839891109718⟩, ⟨false, 2832892839891109718⟩⟩ ⟨⟨false, 29697257368706625⟩, ⟨false, 29697257368706625⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S14G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S14G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨257, 200⟩ ⟨211, 160⟩ ⟨3, 1⟩ supCol3N10To14S14G0B0.c ⟨⟨false, 2559199450217940829⟩, ⟨false, 2559199450217940829⟩⟩ ⟨⟨false, 2832892839891109718⟩, ⟨false, 2832892839891109718⟩⟩ ⟨⟨false, 29697257368706625⟩, ⟨false, 29697257368706625⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N10To14S14G0B0.highPanels))) = []))))))
    supCol3N10To14S14G0B0_fin

private theorem supCol3N10To14S14G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨257, 200⟩ ⟨211, 160⟩ ⟨3, 1⟩ ⟨450500841, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2559199450217940829⟩ supCol3N10To14S14G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N10To14S14G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N10To14S14G0B0] at hsc
  cases hsc with
  | head => exact supCol3N10To14S14G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N10To14Strip14_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip14 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N10To14Strip14_head supCol3N10To14Strip14_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N10To14S14G0] at hgrp
  cases hgrp with
  | head => exact supCol3N10To14S14G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N10To14Strip15_dbase :
    computeStripDBaseHi supCol3N10To14Strip15.rhoLo supCol3N10To14Strip15.rhoHi supCol3N10To14Strip15.R
      supCol3N10To14Strip15.bRhoHiHi supCol3N10To14Strip15.bRhoLoHi supCol3N10To14Strip15.sRhoLo = some ⟨false, 2586962436461544248⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Strip15_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip15 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S15G0_head :
    checkSupportHGroupHeader ⟨541, 400⟩ supCol3N10To14S15G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S15G0B0_bds :
    computeSubcellBounds ⟨211, 160⟩ ⟨541, 400⟩ ⟨3, 1⟩ ⟨445666117, 500000000⟩ ⟨false, 2586962436461544248⟩
      ⟨73937, 100000⟩ ⟨1, 1⟩ supCol3N10To14S15G0B0 =
      some (⟨⟨false, 2586962436461544248⟩, ⟨false, 2586962436461544248⟩⟩, ⟨⟨false, 3010772157744737541⟩, ⟨false, 3010772157744737541⟩⟩, ⟨⟨false, 33139546861588808⟩, ⟨false, 33139546861588808⟩⟩, ⟨⟨false, 195466867344959725⟩, ⟨false, 195466867344959725⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S15G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨211, 160⟩ ⟨541, 400⟩ ⟨3, 1⟩ supCol3N10To14S15G0B0.c
      ⟨⟨false, 2586962436461544248⟩, ⟨false, 2586962436461544248⟩⟩ ⟨⟨false, 3010772157744737541⟩, ⟨false, 3010772157744737541⟩⟩ ⟨⟨false, 33139546861588808⟩, ⟨false, 33139546861588808⟩⟩ ⟨⟨false, 195466867344959725⟩, ⟨false, 195466867344959725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S15G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨31, 100⟩, [(⟨false, 29204997118468573⟩, ⟨false, 149123279144506974⟩), (⟨false, 28296748225160765⟩, ⟨false, 143000918621831034⟩), (⟨false, 27408134385169240⟩, ⟨false, 137550833102221953⟩), (⟨false, 26559860944429431⟩, ⟨false, 132666529631854536⟩), (⟨false, 25762503469521498⟩, ⟨false, 128260943298051375⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S15G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨211, 160⟩ ⟨541, 400⟩ ⟨3, 1⟩ supCol3N10To14S15G0B0.c
      ⟨⟨false, 2586962436461544248⟩, ⟨false, 2586962436461544248⟩⟩ ⟨⟨false, 3010772157744737541⟩, ⟨false, 3010772157744737541⟩⟩ ⟨⟨false, 33139546861588808⟩, ⟨false, 33139546861588808⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S15G0B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨5755, 8192⟩, [⟨false, 2463129705856110⟩, ⟨false, 1681432425562851⟩, ⟨false, 1167312961473741⟩, ⟨false, 823257048519775⟩, ⟨false, 589020965972856⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S15G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨211, 160⟩ ⟨541, 400⟩ ⟨3, 1⟩ supCol3N10To14S15G0B0.c
      ⟨⟨false, 2586962436461544248⟩, ⟨false, 2586962436461544248⟩⟩ ⟨⟨false, 3010772157744737541⟩, ⟨false, 3010772157744737541⟩⟩ ⟨⟨false, 33139546861588808⟩, ⟨false, 33139546861588808⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S15G0B0.highPanels =
      [some ⟨⟨5755, 8192⟩, ⟨1023, 1024⟩, [⟨false, 13298309652819512⟩, ⟨false, 12171806229249295⟩, ⟨false, 11210344581525604⟩, ⟨false, 10383268807453323⟩, ⟨false, 9666457735581936⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S15G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨211, 160⟩ ⟨541, 400⟩ ⟨3, 1⟩ ⟨445666117, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨73937, 100000⟩ ⟨1, 1⟩ supCol3N10To14S15G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨31, 100⟩, [(⟨false, 29204997118468573⟩, ⟨false, 149123279144506974⟩), (⟨false, 28296748225160765⟩, ⟨false, 143000918621831034⟩), (⟨false, 27408134385169240⟩, ⟨false, 137550833102221953⟩), (⟨false, 26559860944429431⟩, ⟨false, 132666529631854536⟩), (⟨false, 25762503469521498⟩, ⟨false, 128260943298051375⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨5755, 8192⟩, [⟨false, 2463129705856110⟩, ⟨false, 1681432425562851⟩, ⟨false, 1167312961473741⟩, ⟨false, 823257048519775⟩, ⟨false, 589020965972856⟩]⟩,
      some ⟨⟨5755, 8192⟩, ⟨1023, 1024⟩, [⟨false, 13298309652819512⟩, ⟨false, 12171806229249295⟩, ⟨false, 11210344581525604⟩, ⟨false, 10383268807453323⟩, ⟨false, 9666457735581936⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S15G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨211, 160⟩ ⟨541, 400⟩ ⟨3, 1⟩ ⟨445666117, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2586962436461544248⟩ ⟨73937, 100000⟩ ⟨1, 1⟩ supCol3N10To14S15G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N10To14S15G0B0_bds supCol3N10To14Sl03_a0_eq supCol3N10To14Sl03_endN_eq supCol3N10To14Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨211, 160⟩ ⟨541, 400⟩ ⟨3, 1⟩ supCol3N10To14S15G0B0.c ⟨⟨false, 2586962436461544248⟩, ⟨false, 2586962436461544248⟩⟩ ⟨⟨false, 3010772157744737541⟩, ⟨false, 3010772157744737541⟩⟩ ⟨⟨false, 33139546861588808⟩, ⟨false, 33139546861588808⟩⟩ ⟨⟨false, 195466867344959725⟩, ⟨false, 195466867344959725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S15G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S15G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨211, 160⟩ ⟨541, 400⟩ ⟨3, 1⟩ supCol3N10To14S15G0B0.c ⟨⟨false, 2586962436461544248⟩, ⟨false, 2586962436461544248⟩⟩ ⟨⟨false, 3010772157744737541⟩, ⟨false, 3010772157744737541⟩⟩ ⟨⟨false, 33139546861588808⟩, ⟨false, 33139546861588808⟩⟩ ⟨⟨false, 195466867344959725⟩, ⟨false, 195466867344959725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N10To14S15G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨211, 160⟩ ⟨541, 400⟩ ⟨3, 1⟩ supCol3N10To14S15G0B0.c ⟨⟨false, 2586962436461544248⟩, ⟨false, 2586962436461544248⟩⟩ ⟨⟨false, 3010772157744737541⟩, ⟨false, 3010772157744737541⟩⟩ ⟨⟨false, 33139546861588808⟩, ⟨false, 33139546861588808⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S15G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S15G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨211, 160⟩ ⟨541, 400⟩ ⟨3, 1⟩ supCol3N10To14S15G0B0.c ⟨⟨false, 2586962436461544248⟩, ⟨false, 2586962436461544248⟩⟩ ⟨⟨false, 3010772157744737541⟩, ⟨false, 3010772157744737541⟩⟩ ⟨⟨false, 33139546861588808⟩, ⟨false, 33139546861588808⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S15G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S15G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨211, 160⟩ ⟨541, 400⟩ ⟨3, 1⟩ supCol3N10To14S15G0B0.c ⟨⟨false, 2586962436461544248⟩, ⟨false, 2586962436461544248⟩⟩ ⟨⟨false, 3010772157744737541⟩, ⟨false, 3010772157744737541⟩⟩ ⟨⟨false, 33139546861588808⟩, ⟨false, 33139546861588808⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N10To14S15G0B0.highPanels))) = []))))))
    supCol3N10To14S15G0B0_fin

private theorem supCol3N10To14S15G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨211, 160⟩ ⟨541, 400⟩ ⟨3, 1⟩ ⟨445666117, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2586962436461544248⟩ supCol3N10To14S15G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N10To14S15G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N10To14S15G0B0] at hsc
  cases hsc with
  | head => exact supCol3N10To14S15G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N10To14Strip15_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip15 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N10To14Strip15_head supCol3N10To14Strip15_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N10To14S15G0] at hgrp
  cases hgrp with
  | head => exact supCol3N10To14S15G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N10To14Strip16_dbase :
    computeStripDBaseHi supCol3N10To14Strip16.rhoLo supCol3N10To14Strip16.rhoHi supCol3N10To14Strip16.R
      supCol3N10To14Strip16.bRhoHiHi supCol3N10To14Strip16.bRhoLoHi supCol3N10To14Strip16.sRhoLo = some ⟨false, 2642997416875505979⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14Strip16_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip16 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S16G0_head :
    checkSupportHGroupHeader ⟨71, 50⟩ supCol3N10To14S16G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S16G0B0_bds :
    computeSubcellBounds ⟨541, 400⟩ ⟨71, 50⟩ ⟨3, 1⟩ ⟨54527177, 62500000⟩ ⟨false, 2642997416875505979⟩
      ⟨35211, 50000⟩ ⟨1, 1⟩ supCol3N10To14S16G0B0 =
      some (⟨⟨false, 2642997416875505979⟩, ⟨false, 2642997416875505979⟩⟩, ⟨⟨false, 3366530793451993176⟩, ⟨false, 3366530793451993176⟩⟩, ⟨⟨false, 40200370110102856⟩, ⟨false, 40200370110102856⟩⟩, ⟨⟨false, 215285557325826907⟩, ⟨false, 215285557325826907⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S16G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨541, 400⟩ ⟨71, 50⟩ ⟨3, 1⟩ supCol3N10To14S16G0B0.c
      ⟨⟨false, 2642997416875505979⟩, ⟨false, 2642997416875505979⟩⟩ ⟨⟨false, 3366530793451993176⟩, ⟨false, 3366530793451993176⟩⟩ ⟨⟨false, 40200370110102856⟩, ⟨false, 40200370110102856⟩⟩ ⟨⟨false, 215285557325826907⟩, ⟨false, 215285557325826907⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S16G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5581, 25600⟩, [(⟨false, 20981061750498322⟩, ⟨false, 144387458174121345⟩), (⟨false, 21251149182531621⟩, ⟨false, 139618700127199045⟩), (⟨false, 21400440605102943⟩, ⟨false, 135213763504935327⟩), (⟨false, 21453432297353588⟩, ⟨false, 131137224625408653⟩), (⟨false, 21431321530330407⟩, ⟨false, 127355667323019876⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S16G0B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨541, 400⟩ ⟨71, 50⟩ ⟨3, 1⟩ supCol3N10To14S16G0B0.c
      ⟨⟨false, 2642997416875505979⟩, ⟨false, 2642997416875505979⟩⟩ ⟨⟨false, 3366530793451993176⟩, ⟨false, 3366530793451993176⟩⟩ ⟨⟨false, 40200370110102856⟩, ⟨false, 40200370110102856⟩⟩ ⟨⟨false, 215285557325826907⟩, ⟨false, 215285557325826907⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S16G0B0.lowPanels =
      [some ⟨⟨5581, 25600⟩, ⟨31, 100⟩, [(⟨false, 9668164439931275⟩, ⟨false, 6937530331626152⟩), (⟨false, 8396654074879127⟩, ⟨false, 5504182638735438⟩), (⟨false, 7258566646394947⟩, ⟨false, 4377736682045513⟩), (⟨false, 6254675863339330⟩, ⟨false, 3490155788130092⟩), (⟨false, 5378694844164572⟩, ⟨false, 2788986482115290⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S16G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨541, 400⟩ ⟨71, 50⟩ ⟨3, 1⟩ supCol3N10To14S16G0B0.c
      ⟨⟨false, 2642997416875505979⟩, ⟨false, 2642997416875505979⟩⟩ ⟨⟨false, 3366530793451993176⟩, ⟨false, 3366530793451993176⟩⟩ ⟨⟨false, 40200370110102856⟩, ⟨false, 40200370110102856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N10To14S16G0B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨43, 64⟩, [⟨false, 2876096897227930⟩, ⟨false, 1981461243298338⟩, ⟨false, 1387742159346676⟩, ⟨false, 987594952803190⟩, ⟨false, 713598524450968⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S16G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨541, 400⟩ ⟨71, 50⟩ ⟨3, 1⟩ supCol3N10To14S16G0B0.c
      ⟨⟨false, 2642997416875505979⟩, ⟨false, 2642997416875505979⟩⟩ ⟨⟨false, 3366530793451993176⟩, ⟨false, 3366530793451993176⟩⟩ ⟨⟨false, 40200370110102856⟩, ⟨false, 40200370110102856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N10To14S16G0B0.highPanels =
      [some ⟨⟨43, 64⟩, ⟨1023, 1024⟩, [⟨false, 14586151515997787⟩, ⟨false, 13319242794058583⟩, ⟨false, 12247557183199046⟩, ⟨false, 11331421741295980⟩, ⟨false, 10541451705878005⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N10To14S16G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨541, 400⟩ ⟨71, 50⟩ ⟨3, 1⟩ ⟨54527177, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨35211, 50000⟩ ⟨1, 1⟩ supCol3N10To14S16G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5581, 25600⟩, [(⟨false, 20981061750498322⟩, ⟨false, 144387458174121345⟩), (⟨false, 21251149182531621⟩, ⟨false, 139618700127199045⟩), (⟨false, 21400440605102943⟩, ⟨false, 135213763504935327⟩), (⟨false, 21453432297353588⟩, ⟨false, 131137224625408653⟩), (⟨false, 21431321530330407⟩, ⟨false, 127355667323019876⟩)]⟩,
      some ⟨⟨5581, 25600⟩, ⟨31, 100⟩, [(⟨false, 9668164439931275⟩, ⟨false, 6937530331626152⟩), (⟨false, 8396654074879127⟩, ⟨false, 5504182638735438⟩), (⟨false, 7258566646394947⟩, ⟨false, 4377736682045513⟩), (⟨false, 6254675863339330⟩, ⟨false, 3490155788130092⟩), (⟨false, 5378694844164572⟩, ⟨false, 2788986482115290⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨43, 64⟩, [⟨false, 2876096897227930⟩, ⟨false, 1981461243298338⟩, ⟨false, 1387742159346676⟩, ⟨false, 987594952803190⟩, ⟨false, 713598524450968⟩]⟩,
      some ⟨⟨43, 64⟩, ⟨1023, 1024⟩, [⟨false, 14586151515997787⟩, ⟨false, 13319242794058583⟩, ⟨false, 12247557183199046⟩, ⟨false, 11331421741295980⟩, ⟨false, 10541451705878005⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N10To14S16G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨541, 400⟩ ⟨71, 50⟩ ⟨3, 1⟩ ⟨54527177, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2642997416875505979⟩ ⟨35211, 50000⟩ ⟨1, 1⟩ supCol3N10To14S16G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N10To14S16G0B0_bds supCol3N10To14Sl03_a0_eq supCol3N10To14Sl03_endN_eq supCol3N10To14Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨541, 400⟩ ⟨71, 50⟩ ⟨3, 1⟩ supCol3N10To14S16G0B0.c ⟨⟨false, 2642997416875505979⟩, ⟨false, 2642997416875505979⟩⟩ ⟨⟨false, 3366530793451993176⟩, ⟨false, 3366530793451993176⟩⟩ ⟨⟨false, 40200370110102856⟩, ⟨false, 40200370110102856⟩⟩ ⟨⟨false, 215285557325826907⟩, ⟨false, 215285557325826907⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S16G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S16G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨541, 400⟩ ⟨71, 50⟩ ⟨3, 1⟩ supCol3N10To14S16G0B0.c ⟨⟨false, 2642997416875505979⟩, ⟨false, 2642997416875505979⟩⟩ ⟨⟨false, 3366530793451993176⟩, ⟨false, 3366530793451993176⟩⟩ ⟨⟨false, 40200370110102856⟩, ⟨false, 40200370110102856⟩⟩ ⟨⟨false, 215285557325826907⟩, ⟨false, 215285557325826907⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S16G0B0.lowPanels)) (congrArg₂ List.append supCol3N10To14S16G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨541, 400⟩ ⟨71, 50⟩ ⟨3, 1⟩ supCol3N10To14S16G0B0.c ⟨⟨false, 2642997416875505979⟩, ⟨false, 2642997416875505979⟩⟩ ⟨⟨false, 3366530793451993176⟩, ⟨false, 3366530793451993176⟩⟩ ⟨⟨false, 40200370110102856⟩, ⟨false, 40200370110102856⟩⟩ ⟨⟨false, 215285557325826907⟩, ⟨false, 215285557325826907⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N10To14S16G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨541, 400⟩ ⟨71, 50⟩ ⟨3, 1⟩ supCol3N10To14S16G0B0.c ⟨⟨false, 2642997416875505979⟩, ⟨false, 2642997416875505979⟩⟩ ⟨⟨false, 3366530793451993176⟩, ⟨false, 3366530793451993176⟩⟩ ⟨⟨false, 40200370110102856⟩, ⟨false, 40200370110102856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N10To14S16G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S16G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨541, 400⟩ ⟨71, 50⟩ ⟨3, 1⟩ supCol3N10To14S16G0B0.c ⟨⟨false, 2642997416875505979⟩, ⟨false, 2642997416875505979⟩⟩ ⟨⟨false, 3366530793451993176⟩, ⟨false, 3366530793451993176⟩⟩ ⟨⟨false, 40200370110102856⟩, ⟨false, 40200370110102856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N10To14S16G0B0.highPanels)) (congrArg₂ List.append supCol3N10To14S16G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨541, 400⟩ ⟨71, 50⟩ ⟨3, 1⟩ supCol3N10To14S16G0B0.c ⟨⟨false, 2642997416875505979⟩, ⟨false, 2642997416875505979⟩⟩ ⟨⟨false, 3366530793451993176⟩, ⟨false, 3366530793451993176⟩⟩ ⟨⟨false, 40200370110102856⟩, ⟨false, 40200370110102856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N10To14S16G0B0.highPanels))) = []))))))
    supCol3N10To14S16G0B0_fin

private theorem supCol3N10To14S16G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨541, 400⟩ ⟨71, 50⟩ ⟨3, 1⟩ ⟨54527177, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2642997416875505979⟩ supCol3N10To14S16G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N10To14S16G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N10To14S16G0B0] at hsc
  cases hsc with
  | head => exact supCol3N10To14S16G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N10To14Strip16_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N10To14Strip16 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N10To14Strip16_head supCol3N10To14Strip16_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N10To14S16G0] at hgrp
  cases hgrp with
  | head => exact supCol3N10To14S16G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
