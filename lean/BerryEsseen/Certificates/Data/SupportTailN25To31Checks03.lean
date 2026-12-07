module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN25To31Data

/-!
# Bounded-Support Prawitz Upper-Tail Cover `25 ≤ n ≤ 31` on `[19/10, 37/5]` (`R = 2r + 5/2`) — Kernel Verification (Slice 03)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN25To31Sl03_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Sl03_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Sl03_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip12_dbase :
    computeStripDBaseHi supTailN25To31Strip12.rhoLo supTailN25To31Strip12.rhoHi supTailN25To31Strip12.R
      supTailN25To31Strip12.bRhoHiHi supTailN25To31Strip12.bRhoLoHi supTailN25To31Strip12.sRhoLo = some ⟨false, 10782908880484920458⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip12_head :
    checkSupportStripHeader [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip12 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S12G0_head :
    checkSupportHGroupHeader ⟨37, 5⟩ supTailN25To31S12G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S12G0B0_bds :
    computeSubcellBounds ⟨241, 40⟩ ⟨37, 5⟩ ⟨173, 10⟩ ⟨16316279, 62500000⟩ ⟨false, 10782908880484920458⟩
      ⟨13513, 100000⟩ ⟨1, 1⟩ supTailN25To31S12G0B0 =
      some (⟨⟨false, 9684540638697514599⟩, ⟨false, 9684540638697514599⟩⟩, ⟨⟨false, 139976070332575201151⟩, ⟨false, 139976070332575201151⟩⟩, ⟨⟨false, 1751539084263675584⟩, ⟨false, 1751539084263675584⟩⟩, ⟨⟨false, 1421051398228429943⟩, ⟨false, 1421051398228429943⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S12G0B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨241, 40⟩ ⟨37, 5⟩ ⟨173, 10⟩ supTailN25To31S12G0B0.c
      ⟨⟨false, 9684540638697514599⟩, ⟨false, 9684540638697514599⟩⟩ ⟨⟨false, 139976070332575201151⟩, ⟨false, 139976070332575201151⟩⟩ ⟨⟨false, 1751539084263675584⟩, ⟨false, 1751539084263675584⟩⟩ ⟨⟨false, 1421051398228429943⟩, ⟨false, 1421051398228429943⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S12G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨11, 25⟩, [(⟨false, 91401930928920207⟩, ⟨false, 302895426729763427⟩), (⟨false, 93279428335219025⟩, ⟨false, 299884072289348141⟩), (⟨false, 95065672543234800⟩, ⟨false, 296941591862693190⟩), (⟨false, 96764582554330991⟩, ⟨false, 294065936646306465⟩), (⟨false, 98379684821014723⟩, ⟨false, 291255396367291382⟩), (⟨false, 99914431278323592⟩, ⟨false, 288508636945375079⟩), (⟨false, 101372168844015628⟩, ⟨false, 285823038583034919⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S12G0B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨241, 40⟩ ⟨37, 5⟩ ⟨173, 10⟩ supTailN25To31S12G0B0.c
      ⟨⟨false, 9684540638697514599⟩, ⟨false, 9684540638697514599⟩⟩ ⟨⟨false, 139976070332575201151⟩, ⟨false, 139976070332575201151⟩⟩ ⟨⟨false, 1751539084263675584⟩, ⟨false, 1751539084263675584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S12G0B0.highPanels =
      [some ⟨⟨11, 25⟩, ⟨3791, 4608⟩, [⟨false, 99470867252396173⟩, ⟨false, 97101085956648136⟩, ⟨false, 94789191549753049⟩, ⟨false, 92533744953466665⟩, ⟨false, 90333343313020129⟩, ⟨false, 88186619077082747⟩, ⟨false, 86092239101250639⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S12G0B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨241, 40⟩ ⟨37, 5⟩ ⟨173, 10⟩ supTailN25To31S12G0B0.c
      ⟨⟨false, 9684540638697514599⟩, ⟨false, 9684540638697514599⟩⟩ ⟨⟨false, 139976070332575201151⟩, ⟨false, 139976070332575201151⟩⟩ ⟨⟨false, 1751539084263675584⟩, ⟨false, 1751539084263675584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S12G0B0.highPanels =
      [some ⟨⟨3791, 4608⟩, ⟨1023, 1024⟩, [⟨false, 15034500150501504⟩, ⟨false, 14919174599441804⟩, ⟨false, 14804862253415138⟩, ⟨false, 14691553496144683⟩, ⟨false, 14579238806971939⟩, ⟨false, 14467908759877174⟩, ⟨false, 14357554022510084⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S12G0B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨241, 40⟩ ⟨37, 5⟩ ⟨173, 10⟩ ⟨16316279, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨13513, 100000⟩ ⟨1, 1⟩ supTailN25To31S12G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨11, 25⟩, [(⟨false, 91401930928920207⟩, ⟨false, 302895426729763427⟩), (⟨false, 93279428335219025⟩, ⟨false, 299884072289348141⟩), (⟨false, 95065672543234800⟩, ⟨false, 296941591862693190⟩), (⟨false, 96764582554330991⟩, ⟨false, 294065936646306465⟩), (⟨false, 98379684821014723⟩, ⟨false, 291255396367291382⟩), (⟨false, 99914431278323592⟩, ⟨false, 288508636945375079⟩), (⟨false, 101372168844015628⟩, ⟨false, 285823038583034919⟩)]⟩]
      [some ⟨⟨11, 25⟩, ⟨3791, 4608⟩, [⟨false, 99470867252396173⟩, ⟨false, 97101085956648136⟩, ⟨false, 94789191549753049⟩, ⟨false, 92533744953466665⟩, ⟨false, 90333343313020129⟩, ⟨false, 88186619077082747⟩, ⟨false, 86092239101250639⟩]⟩,
      some ⟨⟨3791, 4608⟩, ⟨1023, 1024⟩, [⟨false, 15034500150501504⟩, ⟨false, 14919174599441804⟩, ⟨false, 14804862253415138⟩, ⟨false, 14691553496144683⟩, ⟨false, 14579238806971939⟩, ⟨false, 14467908759877174⟩, ⟨false, 14357554022510084⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S12G0B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨241, 40⟩ ⟨37, 5⟩ ⟨173, 10⟩ ⟨16316279, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 10782908880484920458⟩ ⟨13513, 100000⟩ ⟨1, 1⟩ supTailN25To31S12G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S12G0B0_bds supTailN25To31Sl03_a0_eq supTailN25To31Sl03_endN_eq supTailN25To31Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨241, 40⟩ ⟨37, 5⟩ ⟨173, 10⟩ supTailN25To31S12G0B0.c ⟨⟨false, 9684540638697514599⟩, ⟨false, 9684540638697514599⟩⟩ ⟨⟨false, 139976070332575201151⟩, ⟨false, 139976070332575201151⟩⟩ ⟨⟨false, 1751539084263675584⟩, ⟨false, 1751539084263675584⟩⟩ ⟨⟨false, 1421051398228429943⟩, ⟨false, 1421051398228429943⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S12G0B0.lowPanels)) (congrArg₂ List.append supTailN25To31S12G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨241, 40⟩ ⟨37, 5⟩ ⟨173, 10⟩ supTailN25To31S12G0B0.c ⟨⟨false, 9684540638697514599⟩, ⟨false, 9684540638697514599⟩⟩ ⟨⟨false, 139976070332575201151⟩, ⟨false, 139976070332575201151⟩⟩ ⟨⟨false, 1751539084263675584⟩, ⟨false, 1751539084263675584⟩⟩ ⟨⟨false, 1421051398228429943⟩, ⟨false, 1421051398228429943⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN25To31S12G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨241, 40⟩ ⟨37, 5⟩ ⟨173, 10⟩ supTailN25To31S12G0B0.c ⟨⟨false, 9684540638697514599⟩, ⟨false, 9684540638697514599⟩⟩ ⟨⟨false, 139976070332575201151⟩, ⟨false, 139976070332575201151⟩⟩ ⟨⟨false, 1751539084263675584⟩, ⟨false, 1751539084263675584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S12G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S12G0B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨241, 40⟩ ⟨37, 5⟩ ⟨173, 10⟩ supTailN25To31S12G0B0.c ⟨⟨false, 9684540638697514599⟩, ⟨false, 9684540638697514599⟩⟩ ⟨⟨false, 139976070332575201151⟩, ⟨false, 139976070332575201151⟩⟩ ⟨⟨false, 1751539084263675584⟩, ⟨false, 1751539084263675584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S12G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S12G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨241, 40⟩ ⟨37, 5⟩ ⟨173, 10⟩ supTailN25To31S12G0B0.c ⟨⟨false, 9684540638697514599⟩, ⟨false, 9684540638697514599⟩⟩ ⟨⟨false, 139976070332575201151⟩, ⟨false, 139976070332575201151⟩⟩ ⟨⟨false, 1751539084263675584⟩, ⟨false, 1751539084263675584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S12G0B0.highPanels))) = []))))))
    supTailN25To31S12G0B0_fin

private theorem supTailN25To31S12G0_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨241, 40⟩ ⟨37, 5⟩ ⟨173, 10⟩ ⟨16316279, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 10782908880484920458⟩ supTailN25To31S12G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S12G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S12G0B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S12G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN25To31Strip12_ok :
    checkSupportStripSpec [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip12 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN25To31Strip12_head supTailN25To31Strip12_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN25To31S12G0] at hgrp
  cases hgrp with
  | head => exact supTailN25To31S12G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
