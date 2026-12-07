module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Data

/-!
# Bounded-Support Prawitz Cover `6 ≤ n ≤ 7` on `[237/200, 7361/4000]` — Kernel Verification (Slice 01)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N6To7Sl01_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl01_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl01_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip01_dbase :
    computeStripDBaseHi supCol3N6To7Strip01.rhoLo supCol3N6To7Strip01.rhoHi supCol3N6To7Strip01.R
      supCol3N6To7Strip01.bRhoHiHi supCol3N6To7Strip01.bRhoLoHi supCol3N6To7Strip01.sRhoLo = some ⟨false, 2452397149698156398⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip01_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip01 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G0_head :
    checkSupportHGroupHeader ⟨1899, 1600⟩ supCol3N6To7S01G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G0B0_bds :
    computeSubcellBounds ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩ ⟨false, 2452397149698156398⟩
      ⟨42127, 50000⟩ ⟨92127, 100000⟩ supCol3N6To7S01G0B0 =
      some (⟨⟨false, 2430525705329401419⟩, ⟨false, 2430525705329401419⟩⟩, ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩, ⟨⟨false, 14101995029908667⟩, ⟨false, 14101995029908667⟩⟩, ⟨⟨false, 127508797060597268⟩, ⟨false, 127508797060597268⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G0B0.c
      ⟨⟨false, 2430525705329401419⟩, ⟨false, 2430525705329401419⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14101995029908667⟩, ⟨false, 14101995029908667⟩⟩ ⟨⟨false, 127508797060597268⟩, ⟨false, 127508797060597268⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3833, 12800⟩, [(⟨false, 21991041448622728⟩, ⟨false, 173258968251141270⟩), (⟨false, 21530742662041330⟩, ⟨false, 163003516972071232⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G0B0.c
      ⟨⟨false, 2430525705329401419⟩, ⟨false, 2430525705329401419⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14101995029908667⟩, ⟨false, 14101995029908667⟩⟩ ⟨⟨false, 127508797060597268⟩, ⟨false, 127508797060597268⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G0B0.lowPanels =
      [some ⟨⟨3833, 12800⟩, ⟨17, 50⟩, [(⟨false, 3083517894152779⟩, ⟨false, 2309650914436819⟩), (⟨false, 2304687542319625⟩, ⟨false, 1489136924545483⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G0B0.c
      ⟨⟨false, 2430525705329401419⟩, ⟨false, 2430525705329401419⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14101995029908667⟩, ⟨false, 14101995029908667⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G0B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨91, 128⟩, [⟨false, 4866149157562613⟩, ⟨false, 2765390945161262⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G0B0.c
      ⟨⟨false, 2430525705329401419⟩, ⟨false, 2430525705329401419⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14101995029908667⟩, ⟨false, 14101995029908667⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G0B0.highPanels =
      [some ⟨⟨91, 128⟩, ⟨1023, 1024⟩, [⟨false, 18827888356591738⟩, ⟨false, 16727690382627289⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨42127, 50000⟩ ⟨92127, 100000⟩ supCol3N6To7S01G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨3833, 12800⟩, [(⟨false, 21991041448622728⟩, ⟨false, 173258968251141270⟩), (⟨false, 21530742662041330⟩, ⟨false, 163003516972071232⟩)]⟩,
      some ⟨⟨3833, 12800⟩, ⟨17, 50⟩, [(⟨false, 3083517894152779⟩, ⟨false, 2309650914436819⟩), (⟨false, 2304687542319625⟩, ⟨false, 1489136924545483⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨91, 128⟩, [⟨false, 4866149157562613⟩, ⟨false, 2765390945161262⟩]⟩,
      some ⟨⟨91, 128⟩, ⟨1023, 1024⟩, [⟨false, 18827888356591738⟩, ⟨false, 16727690382627289⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ ⟨42127, 50000⟩ ⟨92127, 100000⟩ supCol3N6To7S01G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S01G0B0_bds supCol3N6To7Sl01_a0_eq supCol3N6To7Sl01_endN_eq supCol3N6To7Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G0B0.c ⟨⟨false, 2430525705329401419⟩, ⟨false, 2430525705329401419⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14101995029908667⟩, ⟨false, 14101995029908667⟩⟩ ⟨⟨false, 127508797060597268⟩, ⟨false, 127508797060597268⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G0B0.c ⟨⟨false, 2430525705329401419⟩, ⟨false, 2430525705329401419⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14101995029908667⟩, ⟨false, 14101995029908667⟩⟩ ⟨⟨false, 127508797060597268⟩, ⟨false, 127508797060597268⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G0B0.c ⟨⟨false, 2430525705329401419⟩, ⟨false, 2430525705329401419⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14101995029908667⟩, ⟨false, 14101995029908667⟩⟩ ⟨⟨false, 127508797060597268⟩, ⟨false, 127508797060597268⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S01G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G0B0.c ⟨⟨false, 2430525705329401419⟩, ⟨false, 2430525705329401419⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14101995029908667⟩, ⟨false, 14101995029908667⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S01G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G0B0.c ⟨⟨false, 2430525705329401419⟩, ⟨false, 2430525705329401419⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14101995029908667⟩, ⟨false, 14101995029908667⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S01G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G0B0.c ⟨⟨false, 2430525705329401419⟩, ⟨false, 2430525705329401419⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14101995029908667⟩, ⟨false, 14101995029908667⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S01G0B0.highPanels))) = []))))))
    supCol3N6To7S01G0B0_fin

private theorem supCol3N6To7S01G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ supCol3N6To7S01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S01G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S01G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S01G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N6To7S01G1_head :
    checkSupportHGroupHeader ⟨1899, 1600⟩ supCol3N6To7S01G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G1B0_bds :
    computeSubcellBounds ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩ ⟨false, 2452397149698156398⟩
      ⟨92127, 100000⟩ ⟨376381, 400000⟩ supCol3N6To7S01G1B0 =
      some (⟨⟨false, 2434122377151899813⟩, ⟨false, 2434122377151899813⟩⟩, ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩, ⟨⟨false, 11023890721596976⟩, ⟨false, 11023890721596976⟩⟩, ⟨⟨false, 112737219574393645⟩, ⟨false, 112737219574393645⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B0.c
      ⟨⟨false, 2434122377151899813⟩, ⟨false, 2434122377151899813⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 11023890721596976⟩, ⟨false, 11023890721596976⟩⟩ ⟨⟨false, 112737219574393645⟩, ⟨false, 112737219574393645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 23856500308076146⟩, ⟨false, 175771266617736961⟩), (⟨false, 22961677986325825⟩, ⟨false, 164739710784933790⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B0.c
      ⟨⟨false, 2434122377151899813⟩, ⟨false, 2434122377151899813⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 11023890721596976⟩, ⟨false, 11023890721596976⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G1B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨203, 256⟩, [⟨false, 9036715449048555⟩, ⟨false, 6024477982456867⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B0.c
      ⟨⟨false, 2434122377151899813⟩, ⟨false, 2434122377151899813⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 11023890721596976⟩, ⟨false, 11023890721596976⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G1B0.highPanels =
      [some ⟨⟨203, 256⟩, ⟨1023, 1024⟩, [⟨false, 14800894662758745⟩, ⟨false, 13722763644574837⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨92127, 100000⟩ ⟨376381, 400000⟩ supCol3N6To7S01G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 23856500308076146⟩, ⟨false, 175771266617736961⟩), (⟨false, 22961677986325825⟩, ⟨false, 164739710784933790⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨203, 256⟩, [⟨false, 9036715449048555⟩, ⟨false, 6024477982456867⟩]⟩,
      some ⟨⟨203, 256⟩, ⟨1023, 1024⟩, [⟨false, 14800894662758745⟩, ⟨false, 13722763644574837⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G1B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ ⟨92127, 100000⟩ ⟨376381, 400000⟩ supCol3N6To7S01G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S01G1B0_bds supCol3N6To7Sl01_a0_eq supCol3N6To7Sl01_endN_eq supCol3N6To7Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B0.c ⟨⟨false, 2434122377151899813⟩, ⟨false, 2434122377151899813⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 11023890721596976⟩, ⟨false, 11023890721596976⟩⟩ ⟨⟨false, 112737219574393645⟩, ⟨false, 112737219574393645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G1B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B0.c ⟨⟨false, 2434122377151899813⟩, ⟨false, 2434122377151899813⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 11023890721596976⟩, ⟨false, 11023890721596976⟩⟩ ⟨⟨false, 112737219574393645⟩, ⟨false, 112737219574393645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S01G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B0.c ⟨⟨false, 2434122377151899813⟩, ⟨false, 2434122377151899813⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 11023890721596976⟩, ⟨false, 11023890721596976⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G1B0.highPanels)) (congrArg₂ List.append supCol3N6To7S01G1B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B0.c ⟨⟨false, 2434122377151899813⟩, ⟨false, 2434122377151899813⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 11023890721596976⟩, ⟨false, 11023890721596976⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G1B0.highPanels)) (congrArg₂ List.append supCol3N6To7S01G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B0.c ⟨⟨false, 2434122377151899813⟩, ⟨false, 2434122377151899813⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 11023890721596976⟩, ⟨false, 11023890721596976⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S01G1B0.highPanels))) = []))))))
    supCol3N6To7S01G1B0_fin

private theorem supCol3N6To7S01G1B1_bds :
    computeSubcellBounds ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩ ⟨false, 2452397149698156398⟩
      ⟨92127, 100000⟩ ⟨376381, 400000⟩ supCol3N6To7S01G1B1 =
      some (⟨⟨false, 2449968123100700891⟩, ⟨false, 2449968123100700891⟩⟩, ⟨⟨false, 2009961809597135228⟩, ⟨false, 2009961809597135228⟩⟩, ⟨⟨false, 13538948510106014⟩, ⟨false, 13538948510106014⟩⟩, ⟨⟨false, 124937363855117637⟩, ⟨false, 124937363855117637⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B1_low0 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B1.c
      ⟨⟨false, 2449968123100700891⟩, ⟨false, 2449968123100700891⟩⟩ ⟨⟨false, 2009961809597135228⟩, ⟨false, 2009961809597135228⟩⟩ ⟨⟨false, 13538948510106014⟩, ⟨false, 13538948510106014⟩⟩ ⟨⟨false, 124937363855117637⟩, ⟨false, 124937363855117637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 14914940788219587⟩, ⟨false, 170078317800527578⟩), (⟨false, 15348722138035109⟩, ⟨false, 161777718333683727⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B1_low1 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B1.c
      ⟨⟨false, 2449968123100700891⟩, ⟨false, 2449968123100700891⟩⟩ ⟨⟨false, 2009961809597135228⟩, ⟨false, 2009961809597135228⟩⟩ ⟨⟨false, 13538948510106014⟩, ⟨false, 13538948510106014⟩⟩ ⟨⟨false, 124937363855117637⟩, ⟨false, 124937363855117637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G1B1.lowPanels =
      [some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 9150769888286440⟩, ⟨false, 10863800497755151⟩), (⟨false, 7484783819699258⟩, ⟨false, 7797471043020240⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B1_high0 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B1.c
      ⟨⟨false, 2449968123100700891⟩, ⟨false, 2449968123100700891⟩⟩ ⟨⟨false, 2009961809597135228⟩, ⟨false, 2009961809597135228⟩⟩ ⟨⟨false, 13538948510106014⟩, ⟨false, 13538948510106014⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G1B1.highPanels =
      [some ⟨⟨7, 20⟩, ⟨5535, 7168⟩, [⟨false, 6396617461201223⟩, ⟨false, 3891525262079922⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B1_high1 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B1.c
      ⟨⟨false, 2449968123100700891⟩, ⟨false, 2449968123100700891⟩⟩ ⟨⟨false, 2009961809597135228⟩, ⟨false, 2009961809597135228⟩⟩ ⟨⟨false, 13538948510106014⟩, ⟨false, 13538948510106014⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G1B1.highPanels =
      [some ⟨⟨5535, 7168⟩, ⟨1023, 1024⟩, [⟨false, 13634076028444950⟩, ⟨false, 12191327245658044⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B1_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨92127, 100000⟩ ⟨376381, 400000⟩ supCol3N6To7S01G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 14914940788219587⟩, ⟨false, 170078317800527578⟩), (⟨false, 15348722138035109⟩, ⟨false, 161777718333683727⟩)]⟩,
      some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 9150769888286440⟩, ⟨false, 10863800497755151⟩), (⟨false, 7484783819699258⟩, ⟨false, 7797471043020240⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨5535, 7168⟩, [⟨false, 6396617461201223⟩, ⟨false, 3891525262079922⟩]⟩,
      some ⟨⟨5535, 7168⟩, ⟨1023, 1024⟩, [⟨false, 13634076028444950⟩, ⟨false, 12191327245658044⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G1B1_ok :
    checkSupportSubcellSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ ⟨92127, 100000⟩ ⟨376381, 400000⟩ supCol3N6To7S01G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S01G1B1_bds supCol3N6To7Sl01_a0_eq supCol3N6To7Sl01_endN_eq supCol3N6To7Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B1.c ⟨⟨false, 2449968123100700891⟩, ⟨false, 2449968123100700891⟩⟩ ⟨⟨false, 2009961809597135228⟩, ⟨false, 2009961809597135228⟩⟩ ⟨⟨false, 13538948510106014⟩, ⟨false, 13538948510106014⟩⟩ ⟨⟨false, 124937363855117637⟩, ⟨false, 124937363855117637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G1B1.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G1B1_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B1.c ⟨⟨false, 2449968123100700891⟩, ⟨false, 2449968123100700891⟩⟩ ⟨⟨false, 2009961809597135228⟩, ⟨false, 2009961809597135228⟩⟩ ⟨⟨false, 13538948510106014⟩, ⟨false, 13538948510106014⟩⟩ ⟨⟨false, 124937363855117637⟩, ⟨false, 124937363855117637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G1B1.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B1.c ⟨⟨false, 2449968123100700891⟩, ⟨false, 2449968123100700891⟩⟩ ⟨⟨false, 2009961809597135228⟩, ⟨false, 2009961809597135228⟩⟩ ⟨⟨false, 13538948510106014⟩, ⟨false, 13538948510106014⟩⟩ ⟨⟨false, 124937363855117637⟩, ⟨false, 124937363855117637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S01G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B1.c ⟨⟨false, 2449968123100700891⟩, ⟨false, 2449968123100700891⟩⟩ ⟨⟨false, 2009961809597135228⟩, ⟨false, 2009961809597135228⟩⟩ ⟨⟨false, 13538948510106014⟩, ⟨false, 13538948510106014⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G1B1.highPanels)) (congrArg₂ List.append supCol3N6To7S01G1B1_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B1.c ⟨⟨false, 2449968123100700891⟩, ⟨false, 2449968123100700891⟩⟩ ⟨⟨false, 2009961809597135228⟩, ⟨false, 2009961809597135228⟩⟩ ⟨⟨false, 13538948510106014⟩, ⟨false, 13538948510106014⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G1B1.highPanels)) (congrArg₂ List.append supCol3N6To7S01G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B1.c ⟨⟨false, 2449968123100700891⟩, ⟨false, 2449968123100700891⟩⟩ ⟨⟨false, 2009961809597135228⟩, ⟨false, 2009961809597135228⟩⟩ ⟨⟨false, 13538948510106014⟩, ⟨false, 13538948510106014⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S01G1B1.highPanels))) = []))))))
    supCol3N6To7S01G1B1_fin

private theorem supCol3N6To7S01G1B2_bds :
    computeSubcellBounds ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩ ⟨false, 2452397149698156398⟩
      ⟨92127, 100000⟩ ⟨376381, 400000⟩ supCol3N6To7S01G1B2 =
      some (⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩, ⟨⟨false, 1930307523853326539⟩, ⟨false, 1930307523853326539⟩⟩, ⟨⟨false, 15122059550779964⟩, ⟨false, 15122059550779964⟩⟩, ⟨⟨false, 132039947175237755⟩, ⟨false, 132039947175237755⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B2_low0 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B2.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930307523853326539⟩, ⟨false, 1930307523853326539⟩⟩ ⟨⟨false, 15122059550779964⟩, ⟨false, 15122059550779964⟩⟩ ⟨⟨false, 132039947175237755⟩, ⟨false, 132039947175237755⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 15695734209559141⟩, ⟨false, 170078317800527578⟩), (⟨false, 16154295413120871⟩, ⟨false, 161777718333683727⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B2_low1 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B2.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930307523853326539⟩, ⟨false, 1930307523853326539⟩⟩ ⟨⟨false, 15122059550779964⟩, ⟨false, 15122059550779964⟩⟩ ⟨⟨false, 132039947175237755⟩, ⟨false, 132039947175237755⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G1B2.lowPanels =
      [some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 9079912100607049⟩, ⟨false, 10798157903789927⟩), (⟨false, 7330315259887307⟩, ⟨false, 7728856669842389⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B2_high0 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B2.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930307523853326539⟩, ⟨false, 1930307523853326539⟩⟩ ⟨⟨false, 15122059550779964⟩, ⟨false, 15122059550779964⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G1B2.highPanels =
      [some ⟨⟨7, 20⟩, ⟨21, 32⟩, [⟨false, 2670166912912472⟩, ⟨false, 1381597493829325⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B2_high1 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B2.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930307523853326539⟩, ⟨false, 1930307523853326539⟩⟩ ⟨⟨false, 15122059550779964⟩, ⟨false, 15122059550779964⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G1B2.highPanels =
      [some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 16744557421233730⟩, ⟨false, 14324471535972852⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B2_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨92127, 100000⟩ ⟨376381, 400000⟩ supCol3N6To7S01G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 15695734209559141⟩, ⟨false, 170078317800527578⟩), (⟨false, 16154295413120871⟩, ⟨false, 161777718333683727⟩)]⟩,
      some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 9079912100607049⟩, ⟨false, 10798157903789927⟩), (⟨false, 7330315259887307⟩, ⟨false, 7728856669842389⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨21, 32⟩, [⟨false, 2670166912912472⟩, ⟨false, 1381597493829325⟩]⟩,
      some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 16744557421233730⟩, ⟨false, 14324471535972852⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G1B2_ok :
    checkSupportSubcellSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ ⟨92127, 100000⟩ ⟨376381, 400000⟩ supCol3N6To7S01G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S01G1B2_bds supCol3N6To7Sl01_a0_eq supCol3N6To7Sl01_endN_eq supCol3N6To7Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B2.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930307523853326539⟩, ⟨false, 1930307523853326539⟩⟩ ⟨⟨false, 15122059550779964⟩, ⟨false, 15122059550779964⟩⟩ ⟨⟨false, 132039947175237755⟩, ⟨false, 132039947175237755⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G1B2.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G1B2_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B2.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930307523853326539⟩, ⟨false, 1930307523853326539⟩⟩ ⟨⟨false, 15122059550779964⟩, ⟨false, 15122059550779964⟩⟩ ⟨⟨false, 132039947175237755⟩, ⟨false, 132039947175237755⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G1B2.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B2.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930307523853326539⟩, ⟨false, 1930307523853326539⟩⟩ ⟨⟨false, 15122059550779964⟩, ⟨false, 15122059550779964⟩⟩ ⟨⟨false, 132039947175237755⟩, ⟨false, 132039947175237755⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S01G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B2.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930307523853326539⟩, ⟨false, 1930307523853326539⟩⟩ ⟨⟨false, 15122059550779964⟩, ⟨false, 15122059550779964⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G1B2.highPanels)) (congrArg₂ List.append supCol3N6To7S01G1B2_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B2.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930307523853326539⟩, ⟨false, 1930307523853326539⟩⟩ ⟨⟨false, 15122059550779964⟩, ⟨false, 15122059550779964⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G1B2.highPanels)) (congrArg₂ List.append supCol3N6To7S01G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B2.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930307523853326539⟩, ⟨false, 1930307523853326539⟩⟩ ⟨⟨false, 15122059550779964⟩, ⟨false, 15122059550779964⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S01G1B2.highPanels))) = []))))))
    supCol3N6To7S01G1B2_fin

private theorem supCol3N6To7S01G1B3_bds :
    computeSubcellBounds ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩ ⟨false, 2452397149698156398⟩
      ⟨92127, 100000⟩ ⟨376381, 400000⟩ supCol3N6To7S01G1B3 =
      some (⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩, ⟨⟨false, 1856979944849975629⟩, ⟨false, 1856979944849975629⟩⟩, ⟨⟨false, 15987263646621742⟩, ⟨false, 15987263646621742⟩⟩, ⟨⟨false, 135764723172146180⟩, ⟨false, 135764723172146180⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B3_low0 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B3.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1856979944849975629⟩, ⟨false, 1856979944849975629⟩⟩ ⟨⟨false, 15987263646621742⟩, ⟨false, 15987263646621742⟩⟩ ⟨⟨false, 135764723172146180⟩, ⟨false, 135764723172146180⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1043, 5120⟩, [(⟨false, 11197597014227605⟩, ⟨false, 158966619527624198⟩), (⟨false, 11922439601072752⟩, ⟨false, 152722607504217512⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B3_low1 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B3.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1856979944849975629⟩, ⟨false, 1856979944849975629⟩⟩ ⟨⟨false, 15987263646621742⟩, ⟨false, 15987263646621742⟩⟩ ⟨⟨false, 135764723172146180⟩, ⟨false, 135764723172146180⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G1B3.lowPanels =
      [some ⟨⟨1043, 5120⟩, ⟨7, 20⟩, [(⟨false, 13877147929452275⟩, ⟨false, 21880661516914825⟩), (⟨false, 11809552567013903⟩, ⟨false, 16751551624329212⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B3_high0 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B3.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1856979944849975629⟩, ⟨false, 1856979944849975629⟩⟩ ⟨⟨false, 15987263646621742⟩, ⟨false, 15987263646621742⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G1B3.highPanels =
      [some ⟨⟨7, 20⟩, ⟨8143, 12800⟩, [⟨false, 2381056463618260⟩, ⟨false, 1195089276801147⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B3_high1 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B3.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1856979944849975629⟩, ⟨false, 1856979944849975629⟩⟩ ⟨⟨false, 15987263646621742⟩, ⟨false, 15987263646621742⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G1B3.highPanels =
      [some ⟨⟨8143, 12800⟩, ⟨1023, 1024⟩, [⟨false, 16903047149492746⟩, ⟨false, 14409240282684930⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B3_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨92127, 100000⟩ ⟨376381, 400000⟩ supCol3N6To7S01G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1043, 5120⟩, [(⟨false, 11197597014227605⟩, ⟨false, 158966619527624198⟩), (⟨false, 11922439601072752⟩, ⟨false, 152722607504217512⟩)]⟩,
      some ⟨⟨1043, 5120⟩, ⟨7, 20⟩, [(⟨false, 13877147929452275⟩, ⟨false, 21880661516914825⟩), (⟨false, 11809552567013903⟩, ⟨false, 16751551624329212⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨8143, 12800⟩, [⟨false, 2381056463618260⟩, ⟨false, 1195089276801147⟩]⟩,
      some ⟨⟨8143, 12800⟩, ⟨1023, 1024⟩, [⟨false, 16903047149492746⟩, ⟨false, 14409240282684930⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G1B3_ok :
    checkSupportSubcellSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ ⟨92127, 100000⟩ ⟨376381, 400000⟩ supCol3N6To7S01G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S01G1B3_bds supCol3N6To7Sl01_a0_eq supCol3N6To7Sl01_endN_eq supCol3N6To7Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1856979944849975629⟩, ⟨false, 1856979944849975629⟩⟩ ⟨⟨false, 15987263646621742⟩, ⟨false, 15987263646621742⟩⟩ ⟨⟨false, 135764723172146180⟩, ⟨false, 135764723172146180⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G1B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G1B3_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1856979944849975629⟩, ⟨false, 1856979944849975629⟩⟩ ⟨⟨false, 15987263646621742⟩, ⟨false, 15987263646621742⟩⟩ ⟨⟨false, 135764723172146180⟩, ⟨false, 135764723172146180⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G1B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1856979944849975629⟩, ⟨false, 1856979944849975629⟩⟩ ⟨⟨false, 15987263646621742⟩, ⟨false, 15987263646621742⟩⟩ ⟨⟨false, 135764723172146180⟩, ⟨false, 135764723172146180⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S01G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1856979944849975629⟩, ⟨false, 1856979944849975629⟩⟩ ⟨⟨false, 15987263646621742⟩, ⟨false, 15987263646621742⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G1B3.highPanels)) (congrArg₂ List.append supCol3N6To7S01G1B3_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1856979944849975629⟩, ⟨false, 1856979944849975629⟩⟩ ⟨⟨false, 15987263646621742⟩, ⟨false, 15987263646621742⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G1B3.highPanels)) (congrArg₂ List.append supCol3N6To7S01G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1856979944849975629⟩, ⟨false, 1856979944849975629⟩⟩ ⟨⟨false, 15987263646621742⟩, ⟨false, 15987263646621742⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S01G1B3.highPanels))) = []))))))
    supCol3N6To7S01G1B3_fin

private theorem supCol3N6To7S01G1B4_bds :
    computeSubcellBounds ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩ ⟨false, 2452397149698156398⟩
      ⟨92127, 100000⟩ ⟨376381, 400000⟩ supCol3N6To7S01G1B4 =
      some (⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩, ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩, ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩, ⟨⟨false, 139178123154257758⟩, ⟨false, 139178123154257758⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B4_low0 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 139178123154257758⟩, ⟨false, 139178123154257758⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1497, 20480⟩, [(⟨false, 779985714785935⟩, ⟨false, 76760398111961205⟩), (⟨false, 898187358111809⟩, ⟨false, 76221300483480398⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B4_low1 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 139178123154257758⟩, ⟨false, 139178123154257758⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G1B4.lowPanels =
      [some ⟨⟨1497, 20480⟩, ⟨2407, 10240⟩, [(⟨false, 14224161340805522⟩, ⟨false, 91001005635252321⟩), (⟨false, 14632795426228356⟩, ⟨false, 83710522123189015⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B4_low2 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 139178123154257758⟩, ⟨false, 139178123154257758⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S01G1B4.lowPanels =
      [some ⟨⟨2407, 10240⟩, ⟨6847, 20480⟩, [(⟨false, 9370687795763642⟩, ⟨false, 12349430744944309⟩), (⟨false, 7747001467901273⟩, ⟨false, 9068714266474044⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B4_low3 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 139178123154257758⟩, ⟨false, 139178123154257758⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supCol3N6To7S01G1B4.lowPanels =
      [some ⟨⟨6847, 20480⟩, ⟨7, 20⟩, [(⟨false, 1010124155587398⟩, ⟨false, 701810363055133⟩), (⟨false, 706815147838117⟩, ⟨false, 433075093809361⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B4_high0 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G1B4.highPanels =
      [some ⟨⟨7, 20⟩, ⟨221, 400⟩, [⟨false, 1941146822078244⟩, ⟨false, 971085488752798⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B4_high1 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G1B4.highPanels =
      [some ⟨⟨221, 400⟩, ⟨729, 1024⟩, [⟨false, 1298553067705222⟩, ⟨false, 708171510749854⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B4_high2 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S01G1B4.highPanels =
      [some ⟨⟨729, 1024⟩, ⟨14051, 14336⟩, [⟨false, 15550522068132803⟩, ⟨false, 13468729245925662⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B4_high3 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supCol3N6To7S01G1B4.highPanels =
      [some ⟨⟨14051, 14336⟩, ⟨1023, 1024⟩, [⟨false, 219355338053641⟩, ⟨false, 218060106181396⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G1B4_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨92127, 100000⟩ ⟨376381, 400000⟩ supCol3N6To7S01G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1497, 20480⟩, [(⟨false, 779985714785935⟩, ⟨false, 76760398111961205⟩), (⟨false, 898187358111809⟩, ⟨false, 76221300483480398⟩)]⟩,
      some ⟨⟨1497, 20480⟩, ⟨2407, 10240⟩, [(⟨false, 14224161340805522⟩, ⟨false, 91001005635252321⟩), (⟨false, 14632795426228356⟩, ⟨false, 83710522123189015⟩)]⟩,
      some ⟨⟨2407, 10240⟩, ⟨6847, 20480⟩, [(⟨false, 9370687795763642⟩, ⟨false, 12349430744944309⟩), (⟨false, 7747001467901273⟩, ⟨false, 9068714266474044⟩)]⟩,
      some ⟨⟨6847, 20480⟩, ⟨7, 20⟩, [(⟨false, 1010124155587398⟩, ⟨false, 701810363055133⟩), (⟨false, 706815147838117⟩, ⟨false, 433075093809361⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨221, 400⟩, [⟨false, 1941146822078244⟩, ⟨false, 971085488752798⟩]⟩,
      some ⟨⟨221, 400⟩, ⟨729, 1024⟩, [⟨false, 1298553067705222⟩, ⟨false, 708171510749854⟩]⟩,
      some ⟨⟨729, 1024⟩, ⟨14051, 14336⟩, [⟨false, 15550522068132803⟩, ⟨false, 13468729245925662⟩]⟩,
      some ⟨⟨14051, 14336⟩, ⟨1023, 1024⟩, [⟨false, 219355338053641⟩, ⟨false, 218060106181396⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G1B4_ok :
    checkSupportSubcellSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ ⟨92127, 100000⟩ ⟨376381, 400000⟩ supCol3N6To7S01G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S01G1B4_bds supCol3N6To7Sl01_a0_eq supCol3N6To7Sl01_endN_eq supCol3N6To7Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 139178123154257758⟩, ⟨false, 139178123154257758⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G1B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G1B4_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 139178123154257758⟩, ⟨false, 139178123154257758⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G1B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G1B4_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 139178123154257758⟩, ⟨false, 139178123154257758⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S01G1B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G1B4_low2 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 139178123154257758⟩, ⟨false, 139178123154257758⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (supCol3N6To7S01G1B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G1B4_low3 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 139178123154257758⟩, ⟨false, 139178123154257758⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 (supCol3N6To7S01G1B4.lowPanels))) = []))))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G1B4.highPanels)) (congrArg₂ List.append supCol3N6To7S01G1B4_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G1B4.highPanels)) (congrArg₂ List.append supCol3N6To7S01G1B4_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S01G1B4.highPanels)) (congrArg₂ List.append supCol3N6To7S01G1B4_high2 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (supCol3N6To7S01G1B4.highPanels)) (congrArg₂ List.append supCol3N6To7S01G1B4_high3 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G1B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1825174284996338595⟩, ⟨false, 1825174284996338595⟩⟩ ⟨⟨false, 16801273883209604⟩, ⟨false, 16801273883209604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 (supCol3N6To7S01G1B4.highPanels))) = []))))))))))
    supCol3N6To7S01G1B4_fin

private theorem supCol3N6To7S01G1_ok :
    checkSupportHGroupSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ supCol3N6To7S01G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S01G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S01G1B0, supCol3N6To7S01G1B1, supCol3N6To7S01G1B2, supCol3N6To7S01G1B3, supCol3N6To7S01G1B4] at hsc
  cases hsc with
  | head => exact supCol3N6To7S01G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N6To7S01G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N6To7S01G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N6To7S01G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N6To7S01G1B4_ok
          | tail _ hsc =>
            nomatch hsc

private theorem supCol3N6To7S01G2_head :
    checkSupportHGroupHeader ⟨1899, 1600⟩ supCol3N6To7S01G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G2B0_bds :
    computeSubcellBounds ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩ ⟨false, 2452397149698156398⟩
      ⟨376381, 400000⟩ ⟨192127, 200000⟩ supCol3N6To7S01G2B0 =
      some (⟨⟨false, 2446042463388623976⟩, ⟨false, 2446042463388623976⟩⟩, ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩, ⟨⟨false, 12369714119413432⟩, ⟨false, 12369714119413432⟩⟩, ⟨⟨false, 119420724391165428⟩, ⟨false, 119420724391165428⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B0.c
      ⟨⟨false, 2446042463388623976⟩, ⟨false, 2446042463388623976⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 12369714119413432⟩, ⟨false, 12369714119413432⟩⟩ ⟨⟨false, 119420724391165428⟩, ⟨false, 119420724391165428⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 23955772130695249⟩, ⟨false, 176896163621851716⟩), (⟨false, 22888684082613850⟩, ⟨false, 165816775781993657⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B0.c
      ⟨⟨false, 2446042463388623976⟩, ⟨false, 2446042463388623976⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 12369714119413432⟩, ⟨false, 12369714119413432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G2B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨1429, 1792⟩, [⟨false, 9695583728868861⟩, ⟨false, 6493680766509456⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B0.c
      ⟨⟨false, 2446042463388623976⟩, ⟨false, 2446042463388623976⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 12369714119413432⟩, ⟨false, 12369714119413432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G2B0.highPanels =
      [some ⟨⟨1429, 1792⟩, ⟨1023, 1024⟩, [⟨false, 14238283337165784⟩, ⟨false, 13201762761298277⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨376381, 400000⟩ ⟨192127, 200000⟩ supCol3N6To7S01G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 23955772130695249⟩, ⟨false, 176896163621851716⟩), (⟨false, 22888684082613850⟩, ⟨false, 165816775781993657⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨1429, 1792⟩, [⟨false, 9695583728868861⟩, ⟨false, 6493680766509456⟩]⟩,
      some ⟨⟨1429, 1792⟩, ⟨1023, 1024⟩, [⟨false, 14238283337165784⟩, ⟨false, 13201762761298277⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G2B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ ⟨376381, 400000⟩ ⟨192127, 200000⟩ supCol3N6To7S01G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S01G2B0_bds supCol3N6To7Sl01_a0_eq supCol3N6To7Sl01_endN_eq supCol3N6To7Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B0.c ⟨⟨false, 2446042463388623976⟩, ⟨false, 2446042463388623976⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 12369714119413432⟩, ⟨false, 12369714119413432⟩⟩ ⟨⟨false, 119420724391165428⟩, ⟨false, 119420724391165428⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G2B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G2B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B0.c ⟨⟨false, 2446042463388623976⟩, ⟨false, 2446042463388623976⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 12369714119413432⟩, ⟨false, 12369714119413432⟩⟩ ⟨⟨false, 119420724391165428⟩, ⟨false, 119420724391165428⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S01G2B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B0.c ⟨⟨false, 2446042463388623976⟩, ⟨false, 2446042463388623976⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 12369714119413432⟩, ⟨false, 12369714119413432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G2B0.highPanels)) (congrArg₂ List.append supCol3N6To7S01G2B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B0.c ⟨⟨false, 2446042463388623976⟩, ⟨false, 2446042463388623976⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 12369714119413432⟩, ⟨false, 12369714119413432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G2B0.highPanels)) (congrArg₂ List.append supCol3N6To7S01G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B0.c ⟨⟨false, 2446042463388623976⟩, ⟨false, 2446042463388623976⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 12369714119413432⟩, ⟨false, 12369714119413432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S01G2B0.highPanels))) = []))))))
    supCol3N6To7S01G2B0_fin

private theorem supCol3N6To7S01G2B1_bds :
    computeSubcellBounds ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩ ⟨false, 2452397149698156398⟩
      ⟨376381, 400000⟩ ⟨192127, 200000⟩ supCol3N6To7S01G2B1 =
      some (⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩, ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩, ⟨⟨false, 14739852887346942⟩, ⟨false, 14739852887346942⟩⟩, ⟨⟨false, 130360628138113903⟩, ⟨false, 130360628138113903⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B1_low0 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B1.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14739852887346942⟩, ⟨false, 14739852887346942⟩⟩ ⟨⟨false, 130360628138113903⟩, ⟨false, 130360628138113903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G2B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 15510835553901344⟩, ⟨false, 170078317800527578⟩), (⟨false, 15963539121861245⟩, ⟨false, 161777718333683727⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B1_low1 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B1.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14739852887346942⟩, ⟨false, 14739852887346942⟩⟩ ⟨⟨false, 130360628138113903⟩, ⟨false, 130360628138113903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G2B1.lowPanels =
      [some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 9137384037443140⟩, ⟨false, 10800080749213706⟩), (⟨false, 7399383951849769⟩, ⟨false, 7730874202695188⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B1_high0 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B1.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14739852887346942⟩, ⟨false, 14739852887346942⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G2B1.highPanels =
      [some ⟨⟨7, 20⟩, ⟨187, 256⟩, [⟨false, 4216778056777601⟩, ⟨false, 2336353712361318⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B1_high1 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B1.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14739852887346942⟩, ⟨false, 14739852887346942⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G2B1.highPanels =
      [some ⟨⟨187, 256⟩, ⟨1023, 1024⟩, [⟨false, 15384808954446086⟩, ⟨false, 13482103235707107⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B1_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨376381, 400000⟩ ⟨192127, 200000⟩ supCol3N6To7S01G2B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 15510835553901344⟩, ⟨false, 170078317800527578⟩), (⟨false, 15963539121861245⟩, ⟨false, 161777718333683727⟩)]⟩,
      some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 9137384037443140⟩, ⟨false, 10800080749213706⟩), (⟨false, 7399383951849769⟩, ⟨false, 7730874202695188⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨187, 256⟩, [⟨false, 4216778056777601⟩, ⟨false, 2336353712361318⟩]⟩,
      some ⟨⟨187, 256⟩, ⟨1023, 1024⟩, [⟨false, 15384808954446086⟩, ⟨false, 13482103235707107⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G2B1_ok :
    checkSupportSubcellSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ ⟨376381, 400000⟩ ⟨192127, 200000⟩ supCol3N6To7S01G2B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S01G2B1_bds supCol3N6To7Sl01_a0_eq supCol3N6To7Sl01_endN_eq supCol3N6To7Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B1.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14739852887346942⟩, ⟨false, 14739852887346942⟩⟩ ⟨⟨false, 130360628138113903⟩, ⟨false, 130360628138113903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G2B1.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G2B1_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B1.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14739852887346942⟩, ⟨false, 14739852887346942⟩⟩ ⟨⟨false, 130360628138113903⟩, ⟨false, 130360628138113903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G2B1.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G2B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B1.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14739852887346942⟩, ⟨false, 14739852887346942⟩⟩ ⟨⟨false, 130360628138113903⟩, ⟨false, 130360628138113903⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S01G2B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B1.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14739852887346942⟩, ⟨false, 14739852887346942⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G2B1.highPanels)) (congrArg₂ List.append supCol3N6To7S01G2B1_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B1.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14739852887346942⟩, ⟨false, 14739852887346942⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G2B1.highPanels)) (congrArg₂ List.append supCol3N6To7S01G2B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B1.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 14739852887346942⟩, ⟨false, 14739852887346942⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S01G2B1.highPanels))) = []))))))
    supCol3N6To7S01G2B1_fin

private theorem supCol3N6To7S01G2B2_bds :
    computeSubcellBounds ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩ ⟨false, 2452397149698156398⟩
      ⟨376381, 400000⟩ ⟨192127, 200000⟩ supCol3N6To7S01G2B2 =
      some (⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩, ⟨⟨false, 1994883748211632095⟩, ⟨false, 1994883748211632095⟩⟩, ⟨⟨false, 16232699204160893⟩, ⟨false, 16232699204160893⟩⟩, ⟨⟨false, 136802880051158076⟩, ⟨false, 136802880051158076⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B2_low0 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B2.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1994883748211632095⟩, ⟨false, 1994883748211632095⟩⟩ ⟨⟨false, 16232699204160893⟩, ⟨false, 16232699204160893⟩⟩ ⟨⟨false, 136802880051158076⟩, ⟨false, 136802880051158076⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G2B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4709642433936419⟩, ⟨false, 129630625202727502⟩), (⟨false, 5242989473723115⟩, ⟨false, 126681906639906031⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B2_low1 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B2.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1994883748211632095⟩, ⟨false, 1994883748211632095⟩⟩ ⟨⟨false, 16232699204160893⟩, ⟨false, 16232699204160893⟩⟩ ⟨⟨false, 136802880051158076⟩, ⟨false, 136802880051158076⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G2B2.lowPanels =
      [some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 17443767143181979⟩, ⟨false, 48796832784040529⟩), (⟨false, 16326643378505926⟩, ⟨false, 41221646198274441⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B2_low2 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B2.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1994883748211632095⟩, ⟨false, 1994883748211632095⟩⟩ ⟨⟨false, 16232699204160893⟩, ⟨false, 16232699204160893⟩⟩ ⟨⟨false, 136802880051158076⟩, ⟨false, 136802880051158076⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S01G2B2.lowPanels =
      [some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 2990725348341699⟩, ⟨false, 2396429892951116⟩), (⟨false, 2189102736918955⟩, ⟨false, 1542493003319445⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B2_high0 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B2.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1994883748211632095⟩, ⟨false, 1994883748211632095⟩⟩ ⟨⟨false, 16232699204160893⟩, ⟨false, 16232699204160893⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G2B2.highPanels =
      [some ⟨⟨7, 20⟩, ⟨1709, 2800⟩, [⟨false, 2192760033645249⟩, ⟨false, 1096681058675389⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B2_high1 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B2.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1994883748211632095⟩, ⟨false, 1994883748211632095⟩⟩ ⟨⟨false, 16232699204160893⟩, ⟨false, 16232699204160893⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G2B2.highPanels =
      [some ⟨⟨1709, 2800⟩, ⟨1023, 1024⟩, [⟨false, 17041248898187978⟩, ⟨false, 14478322817687772⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B2_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨376381, 400000⟩ ⟨192127, 200000⟩ supCol3N6To7S01G2B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4709642433936419⟩, ⟨false, 129630625202727502⟩), (⟨false, 5242989473723115⟩, ⟨false, 126681906639906031⟩)]⟩,
      some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 17443767143181979⟩, ⟨false, 48796832784040529⟩), (⟨false, 16326643378505926⟩, ⟨false, 41221646198274441⟩)]⟩,
      some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 2990725348341699⟩, ⟨false, 2396429892951116⟩), (⟨false, 2189102736918955⟩, ⟨false, 1542493003319445⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨1709, 2800⟩, [⟨false, 2192760033645249⟩, ⟨false, 1096681058675389⟩]⟩,
      some ⟨⟨1709, 2800⟩, ⟨1023, 1024⟩, [⟨false, 17041248898187978⟩, ⟨false, 14478322817687772⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G2B2_ok :
    checkSupportSubcellSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ ⟨376381, 400000⟩ ⟨192127, 200000⟩ supCol3N6To7S01G2B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S01G2B2_bds supCol3N6To7Sl01_a0_eq supCol3N6To7Sl01_endN_eq supCol3N6To7Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B2.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1994883748211632095⟩, ⟨false, 1994883748211632095⟩⟩ ⟨⟨false, 16232699204160893⟩, ⟨false, 16232699204160893⟩⟩ ⟨⟨false, 136802880051158076⟩, ⟨false, 136802880051158076⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G2B2.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G2B2_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B2.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1994883748211632095⟩, ⟨false, 1994883748211632095⟩⟩ ⟨⟨false, 16232699204160893⟩, ⟨false, 16232699204160893⟩⟩ ⟨⟨false, 136802880051158076⟩, ⟨false, 136802880051158076⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G2B2.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G2B2_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B2.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1994883748211632095⟩, ⟨false, 1994883748211632095⟩⟩ ⟨⟨false, 16232699204160893⟩, ⟨false, 16232699204160893⟩⟩ ⟨⟨false, 136802880051158076⟩, ⟨false, 136802880051158076⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S01G2B2.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G2B2_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B2.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1994883748211632095⟩, ⟨false, 1994883748211632095⟩⟩ ⟨⟨false, 16232699204160893⟩, ⟨false, 16232699204160893⟩⟩ ⟨⟨false, 136802880051158076⟩, ⟨false, 136802880051158076⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N6To7S01G2B2.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B2.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1994883748211632095⟩, ⟨false, 1994883748211632095⟩⟩ ⟨⟨false, 16232699204160893⟩, ⟨false, 16232699204160893⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G2B2.highPanels)) (congrArg₂ List.append supCol3N6To7S01G2B2_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B2.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1994883748211632095⟩, ⟨false, 1994883748211632095⟩⟩ ⟨⟨false, 16232699204160893⟩, ⟨false, 16232699204160893⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G2B2.highPanels)) (congrArg₂ List.append supCol3N6To7S01G2B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B2.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1994883748211632095⟩, ⟨false, 1994883748211632095⟩⟩ ⟨⟨false, 16232699204160893⟩, ⟨false, 16232699204160893⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S01G2B2.highPanels))) = []))))))
    supCol3N6To7S01G2B2_fin

private theorem supCol3N6To7S01G2B3_bds :
    computeSubcellBounds ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩ ⟨false, 2452397149698156398⟩
      ⟨376381, 400000⟩ ⟨192127, 200000⟩ supCol3N6To7S01G2B3 =
      some (⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩, ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩, ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩, ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B3_low0 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G2B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1497, 20480⟩, [(⟨false, 778997087735063⟩, ⟨false, 76760398111961205⟩), (⟨false, 897048888689220⟩, ⟨false, 76221300483480398⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B3_low1 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G2B3.lowPanels =
      [some ⟨⟨1497, 20480⟩, ⟨1979, 10240⟩, [(⟨false, 9317611617937175⟩, ⟨false, 78456423969085744⟩), (⟨false, 9922765246552473⟩, ⟨false, 73304490597008894⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B3_low2 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S01G2B3.lowPanels =
      [some ⟨⟨1979, 10240⟩, ⟨567, 2048⟩, [(⟨false, 9462113515512192⟩, ⟨false, 19951665561164503⟩), (⟨false, 8707693147384429⟩, ⟨false, 16077670105821416⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B3_low3 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supCol3N6To7S01G2B3.lowPanels =
      [some ⟨⟨567, 2048⟩, ⟨7, 20⟩, [(⟨false, 5797829596753000⟩, ⟨false, 5641182139592207⟩), (⟨false, 4427974314691686⟩, ⟨false, 3827072070499269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B3_high0 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G2B3.highPanels =
      [some ⟨⟨7, 20⟩, ⟨221, 400⟩, [⟨false, 1984724352977247⟩, ⟨false, 999069368387556⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B3_high1 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G2B3.highPanels =
      [some ⟨⟨221, 400⟩, ⟨729, 1024⟩, [⟨false, 1298553067705222⟩, ⟨false, 708171510749854⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B3_high2 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S01G2B3.highPanels =
      [some ⟨⟨729, 1024⟩, ⟨6619, 7168⟩, [⟨false, 12867646861567872⟩, ⟨false, 10857828453910050⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B3_high3 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supCol3N6To7S01G2B3.highPanels =
      [some ⟨⟨6619, 7168⟩, ⟨1023, 1024⟩, [⟨false, 2889921456425563⟩, ⟨false, 2815788672467198⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B3_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨376381, 400000⟩ ⟨192127, 200000⟩ supCol3N6To7S01G2B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1497, 20480⟩, [(⟨false, 778997087735063⟩, ⟨false, 76760398111961205⟩), (⟨false, 897048888689220⟩, ⟨false, 76221300483480398⟩)]⟩,
      some ⟨⟨1497, 20480⟩, ⟨1979, 10240⟩, [(⟨false, 9317611617937175⟩, ⟨false, 78456423969085744⟩), (⟨false, 9922765246552473⟩, ⟨false, 73304490597008894⟩)]⟩,
      some ⟨⟨1979, 10240⟩, ⟨567, 2048⟩, [(⟨false, 9462113515512192⟩, ⟨false, 19951665561164503⟩), (⟨false, 8707693147384429⟩, ⟨false, 16077670105821416⟩)]⟩,
      some ⟨⟨567, 2048⟩, ⟨7, 20⟩, [(⟨false, 5797829596753000⟩, ⟨false, 5641182139592207⟩), (⟨false, 4427974314691686⟩, ⟨false, 3827072070499269⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨221, 400⟩, [⟨false, 1984724352977247⟩, ⟨false, 999069368387556⟩]⟩,
      some ⟨⟨221, 400⟩, ⟨729, 1024⟩, [⟨false, 1298553067705222⟩, ⟨false, 708171510749854⟩]⟩,
      some ⟨⟨729, 1024⟩, ⟨6619, 7168⟩, [⟨false, 12867646861567872⟩, ⟨false, 10857828453910050⟩]⟩,
      some ⟨⟨6619, 7168⟩, ⟨1023, 1024⟩, [⟨false, 2889921456425563⟩, ⟨false, 2815788672467198⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G2B3_ok :
    checkSupportSubcellSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ ⟨376381, 400000⟩ ⟨192127, 200000⟩ supCol3N6To7S01G2B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S01G2B3_bds supCol3N6To7Sl01_a0_eq supCol3N6To7Sl01_endN_eq supCol3N6To7Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G2B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G2B3_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G2B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G2B3_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S01G2B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G2B3_low2 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (supCol3N6To7S01G2B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G2B3_low3 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 (supCol3N6To7S01G2B3.lowPanels))) = []))))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G2B3.highPanels)) (congrArg₂ List.append supCol3N6To7S01G2B3_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G2B3.highPanels)) (congrArg₂ List.append supCol3N6To7S01G2B3_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S01G2B3.highPanels)) (congrArg₂ List.append supCol3N6To7S01G2B3_high2 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (supCol3N6To7S01G2B3.highPanels)) (congrArg₂ List.append supCol3N6To7S01G2B3_high3 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B3.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1930323924631796727⟩, ⟨false, 1930323924631796727⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 (supCol3N6To7S01G2B3.highPanels))) = []))))))))))
    supCol3N6To7S01G2B3_fin

private theorem supCol3N6To7S01G2B4_bds :
    computeSubcellBounds ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩ ⟨false, 2452397149698156398⟩
      ⟨376381, 400000⟩ ⟨192127, 200000⟩ supCol3N6To7S01G2B4 =
      some (⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩, ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩, ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩, ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B4_low0 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G2B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1497, 20480⟩, [(⟨false, 778997087654872⟩, ⟨false, 76760398111961205⟩), (⟨false, 897048888595714⟩, ⟨false, 76221300483480398⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B4_low1 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G2B4.lowPanels =
      [some ⟨⟨1497, 20480⟩, ⟨2193, 10240⟩, [(⟨false, 11751814851762181⟩, ⟨false, 85486060268699238⟩), (⟨false, 12304905261174153⟩, ⟨false, 79229860619584385⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B4_low2 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S01G2B4.lowPanels =
      [some ⟨⟨2193, 10240⟩, ⟨789, 2560⟩, [(⟨false, 9902525015532579⟩, ⟨false, 16169533321638875⟩), (⟨false, 8630993594912384⟩, ⟨false, 12439645498064749⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B4_low3 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supCol3N6To7S01G2B4.lowPanels =
      [some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 2925975685491728⟩, ⟨false, 2394914653646087⟩), (⟨false, 2127006586533497⟩, ⟨false, 1541053747989781⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B4_high0 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G2B4.highPanels =
      [some ⟨⟨7, 20⟩, ⟨19, 35⟩, [⟨false, 1949174546284746⟩, ⟨false, 982368721616546⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B4_high1 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G2B4.highPanels =
      [some ⟨⟨19, 35⟩, ⟨355, 512⟩, [⟨false, 955027650444040⟩, ⟨false, 489998355987491⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B4_high2 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N6To7S01G2B4.highPanels =
      [some ⟨⟨355, 512⟩, ⟨6619, 7168⟩, [⟨false, 13240725130212806⟩, ⟨false, 11089306561584292⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B4_high3 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supCol3N6To7S01G2B4.highPanels =
      [some ⟨⟨6619, 7168⟩, ⟨1023, 1024⟩, [⟨false, 2891452123729093⟩, ⟨false, 2817544113425056⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G2B4_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨376381, 400000⟩ ⟨192127, 200000⟩ supCol3N6To7S01G2B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1497, 20480⟩, [(⟨false, 778997087654872⟩, ⟨false, 76760398111961205⟩), (⟨false, 897048888595714⟩, ⟨false, 76221300483480398⟩)]⟩,
      some ⟨⟨1497, 20480⟩, ⟨2193, 10240⟩, [(⟨false, 11751814851762181⟩, ⟨false, 85486060268699238⟩), (⟨false, 12304905261174153⟩, ⟨false, 79229860619584385⟩)]⟩,
      some ⟨⟨2193, 10240⟩, ⟨789, 2560⟩, [(⟨false, 9902525015532579⟩, ⟨false, 16169533321638875⟩), (⟨false, 8630993594912384⟩, ⟨false, 12439645498064749⟩)]⟩,
      some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 2925975685491728⟩, ⟨false, 2394914653646087⟩), (⟨false, 2127006586533497⟩, ⟨false, 1541053747989781⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨19, 35⟩, [⟨false, 1949174546284746⟩, ⟨false, 982368721616546⟩]⟩,
      some ⟨⟨19, 35⟩, ⟨355, 512⟩, [⟨false, 955027650444040⟩, ⟨false, 489998355987491⟩]⟩,
      some ⟨⟨355, 512⟩, ⟨6619, 7168⟩, [⟨false, 13240725130212806⟩, ⟨false, 11089306561584292⟩]⟩,
      some ⟨⟨6619, 7168⟩, ⟨1023, 1024⟩, [⟨false, 2891452123729093⟩, ⟨false, 2817544113425056⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G2B4_ok :
    checkSupportSubcellSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ ⟨376381, 400000⟩ ⟨192127, 200000⟩ supCol3N6To7S01G2B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S01G2B4_bds supCol3N6To7Sl01_a0_eq supCol3N6To7Sl01_endN_eq supCol3N6To7Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G2B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G2B4_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G2B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G2B4_low1 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S01G2B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G2B4_low2 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (supCol3N6To7S01G2B4.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G2B4_low3 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 139000329811409767⟩, ⟨false, 139000329811409767⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 (supCol3N6To7S01G2B4.lowPanels))) = []))))))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G2B4.highPanels)) (congrArg₂ List.append supCol3N6To7S01G2B4_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G2B4.highPanels)) (congrArg₂ List.append supCol3N6To7S01G2B4_high1 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N6To7S01G2B4.highPanels)) (congrArg₂ List.append supCol3N6To7S01G2B4_high2 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (supCol3N6To7S01G2B4.highPanels)) (congrArg₂ List.append supCol3N6To7S01G2B4_high3 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G2B4.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 1902228933041909064⟩, ⟨false, 1902228933041909064⟩⟩ ⟨⟨false, 16758375666060021⟩, ⟨false, 16758375666060021⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 (supCol3N6To7S01G2B4.highPanels))) = []))))))))))
    supCol3N6To7S01G2B4_fin

private theorem supCol3N6To7S01G2_ok :
    checkSupportHGroupSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ supCol3N6To7S01G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S01G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S01G2B0, supCol3N6To7S01G2B1, supCol3N6To7S01G2B2, supCol3N6To7S01G2B3, supCol3N6To7S01G2B4] at hsc
  cases hsc with
  | head => exact supCol3N6To7S01G2B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N6To7S01G2B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N6To7S01G2B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N6To7S01G2B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N6To7S01G2B4_ok
          | tail _ hsc =>
            nomatch hsc

private theorem supCol3N6To7S01G3_head :
    checkSupportHGroupHeader ⟨1899, 1600⟩ supCol3N6To7S01G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G3B0_bds :
    computeSubcellBounds ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩ ⟨false, 2452397149698156398⟩
      ⟨192127, 200000⟩ ⟨1, 1⟩ supCol3N6To7S01G3B0 =
      some (⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩, ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩, ⟨⟨false, 15559721737540291⟩, ⟨false, 15559721737540291⟩⟩, ⟨⟨false, 133937066553321287⟩, ⟨false, 133937066553321287⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G3B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G3B0.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 15559721737540291⟩, ⟨false, 15559721737540291⟩⟩ ⟨⟨false, 133937066553321287⟩, ⟨false, 133937066553321287⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨115, 512⟩, [(⟨false, 13480885460772089⟩, ⟨false, 165220422505419699⟩), (⟨false, 14114102695765609⟩, ⟨false, 157903375387006310⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G3B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G3B0.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 15559721737540291⟩, ⟨false, 15559721737540291⟩⟩ ⟨⟨false, 133937066553321287⟩, ⟨false, 133937066553321287⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G3B0.lowPanels =
      [some ⟨⟨115, 512⟩, ⟨7, 20⟩, [(⟨false, 11511142413214777⟩, ⟨false, 15642994260468940⟩), (⟨false, 9572383368926367⟩, ⟨false, 11588620097022586⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G3B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G3B0.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 15559721737540291⟩, ⟨false, 15559721737540291⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S01G3B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨167, 256⟩, [⟨false, 2517410571809970⟩, ⟨false, 1277588749009776⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G3B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G3B0.c
      ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 15559721737540291⟩, ⟨false, 15559721737540291⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S01G3B0.highPanels =
      [some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 16777711644245111⟩, ⟨false, 14341718884233422⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S01G3B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨192127, 200000⟩ ⟨1, 1⟩ supCol3N6To7S01G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨115, 512⟩, [(⟨false, 13480885460772089⟩, ⟨false, 165220422505419699⟩), (⟨false, 14114102695765609⟩, ⟨false, 157903375387006310⟩)]⟩,
      some ⟨⟨115, 512⟩, ⟨7, 20⟩, [(⟨false, 11511142413214777⟩, ⟨false, 15642994260468940⟩), (⟨false, 9572383368926367⟩, ⟨false, 11588620097022586⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨167, 256⟩, [⟨false, 2517410571809970⟩, ⟨false, 1277588749009776⟩]⟩,
      some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 16777711644245111⟩, ⟨false, 14341718884233422⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S01G3B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ ⟨192127, 200000⟩ ⟨1, 1⟩ supCol3N6To7S01G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S01G3B0_bds supCol3N6To7Sl01_a0_eq supCol3N6To7Sl01_endN_eq supCol3N6To7Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G3B0.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 15559721737540291⟩, ⟨false, 15559721737540291⟩⟩ ⟨⟨false, 133937066553321287⟩, ⟨false, 133937066553321287⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G3B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G3B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G3B0.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 15559721737540291⟩, ⟨false, 15559721737540291⟩⟩ ⟨⟨false, 133937066553321287⟩, ⟨false, 133937066553321287⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G3B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S01G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G3B0.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 15559721737540291⟩, ⟨false, 15559721737540291⟩⟩ ⟨⟨false, 133937066553321287⟩, ⟨false, 133937066553321287⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S01G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G3B0.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 15559721737540291⟩, ⟨false, 15559721737540291⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S01G3B0.highPanels)) (congrArg₂ List.append supCol3N6To7S01G3B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G3B0.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 15559721737540291⟩, ⟨false, 15559721737540291⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S01G3B0.highPanels)) (congrArg₂ List.append supCol3N6To7S01G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ supCol3N6To7S01G3B0.c ⟨⟨false, 2452397149698156398⟩, ⟨false, 2452397149698156398⟩⟩ ⟨⟨false, 2053650727835015590⟩, ⟨false, 2053650727835015590⟩⟩ ⟨⟨false, 15559721737540291⟩, ⟨false, 15559721737540291⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S01G3B0.highPanels))) = []))))))
    supCol3N6To7S01G3B0_fin

private theorem supCol3N6To7S01G3_ok :
    checkSupportHGroupSpec [6, 7] ⟨759, 640⟩ ⟨1899, 1600⟩ ⟨13, 5⟩ ⟨940240453, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2452397149698156398⟩ supCol3N6To7S01G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S01G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S01G3B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S01G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip01_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip01 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip01_head supCol3N6To7Strip01_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S01G0, supCol3N6To7S01G1, supCol3N6To7S01G2, supCol3N6To7S01G3] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S01G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N6To7S01G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N6To7S01G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N6To7S01G3_ok
        | tail _ hgrp =>
          nomatch hgrp

end BerryEsseen
