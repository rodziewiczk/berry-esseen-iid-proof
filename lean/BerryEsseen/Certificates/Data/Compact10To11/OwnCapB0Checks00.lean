module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.Compact10To11.OwnCapB0Data

@[expose] public section

namespace BerryEsseen

private theorem ownCap1011B0Sl00_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Sl00_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Sl00_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip00_dbase :
    computeStripDBaseHi ownCap1011B0Strip00.rhoLo ownCap1011B0Strip00.rhoHi ownCap1011B0Strip00.R
      ownCap1011B0Strip00.bRhoHiHi ownCap1011B0Strip00.bRhoLoHi ownCap1011B0Strip00.sRhoLo = some ⟨false, 2307765078666361335⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip00_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip00 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S00G0_head :
    checkSupportHGroupHeader ⟨401, 400⟩ ownCap1011B0S00G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S00G0B0_bds :
    computeSubcellBounds ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ⟨1998334259, 2000000000⟩ ⟨false, 2307765078666361335⟩
      ⟨400, 401⟩ ⟨1, 1⟩ ownCap1011B0S00G0B0 =
      some (⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩, ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩, ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩, ⟨⟨false, 15694722374535571⟩, ⟨false, 15694722374535571⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S00G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c
      ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 15694722374535571⟩, ⟨false, 15694722374535571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 746204742287362⟩, ⟨false, 94376189743175823⟩), (⟨false, 796263968389578⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S00G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c
      ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 15694722374535571⟩, ⟨false, 15694722374535571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S00G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 3554756575879190⟩, ⟨false, 34165297818867432⟩), (⟨false, 3445126728248180⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S00G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c
      ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 15694722374535571⟩, ⟨false, 15694722374535571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S00G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2121796759565312⟩, ⟨false, 4585188595393532⟩), (⟨false, 1720401152158899⟩, ⟨false, 3493330542953518⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S00G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c
      ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S00G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 121959376411797⟩, ⟨false, 66570902444197⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S00G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c
      ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S00G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 238717762587914⟩, ⟨false, 151920916272047⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S00G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c
      ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S00G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨26771, 32768⟩, [⟨false, 1520002885553236⟩, ⟨false, 1198499579205251⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S00G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c
      ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S00G0B0.highPanels =
      [some ⟨⟨26771, 32768⟩, ⟨143399, 163840⟩, [⟨false, 3096129362578264⟩, ⟨false, 2751993877233358⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S00G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c
      ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S00G0B0.highPanels =
      [some ⟨⟨143399, 163840⟩, ⟨152943, 163840⟩, [⟨false, 3977464636024259⟩, ⟨false, 3794727655076723⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S00G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c
      ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S00G0B0.highPanels =
      [some ⟨⟨152943, 163840⟩, ⟨1023, 1024⟩, [⟨false, 2296098624500600⟩, ⟨false, 2272403844059810⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ⟨1998334259, 2000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨400, 401⟩ ⟨1, 1⟩ ownCap1011B0S00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 746204742287362⟩, ⟨false, 94376189743175823⟩), (⟨false, 796263968389578⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 3554756575879190⟩, ⟨false, 34165297818867432⟩), (⟨false, 3445126728248180⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2121796759565312⟩, ⟨false, 4585188595393532⟩), (⟨false, 1720401152158899⟩, ⟨false, 3493330542953518⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 121959376411797⟩, ⟨false, 66570902444197⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 238717762587914⟩, ⟨false, 151920916272047⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨26771, 32768⟩, [⟨false, 1520002885553236⟩, ⟨false, 1198499579205251⟩]⟩,
      some ⟨⟨26771, 32768⟩, ⟨143399, 163840⟩, [⟨false, 3096129362578264⟩, ⟨false, 2751993877233358⟩]⟩,
      some ⟨⟨143399, 163840⟩, ⟨152943, 163840⟩, [⟨false, 3977464636024259⟩, ⟨false, 3794727655076723⟩]⟩,
      some ⟨⟨152943, 163840⟩, ⟨1023, 1024⟩, [⟨false, 2296098624500600⟩, ⟨false, 2272403844059810⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S00G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ⟨1998334259, 2000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2307765078666361335⟩ ⟨400, 401⟩ ⟨1, 1⟩ ownCap1011B0S00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S00G0B0_bds ownCap1011B0Sl00_a0_eq ownCap1011B0Sl00_endN_eq ownCap1011B0Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 15694722374535571⟩, ⟨false, 15694722374535571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S00G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S00G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 15694722374535571⟩, ⟨false, 15694722374535571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S00G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S00G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 15694722374535571⟩, ⟨false, 15694722374535571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S00G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S00G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 15694722374535571⟩, ⟨false, 15694722374535571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S00G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S00G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S00G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S00G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S00G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S00G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S00G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S00G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S00G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S00G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S00G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S00G0B0_high5 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ownCap1011B0S00G0B0.c ⟨⟨false, 2307765078666361335⟩, ⟨false, 2307765078666361335⟩⟩ ⟨⟨false, 1164131607450747482⟩, ⟨false, 1164131607450747482⟩⟩ ⟨⟨false, 213652281989263⟩, ⟨false, 213652281989263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 6 (ownCap1011B0S00G0B0.highPanels))) = [])))))))))))))
    ownCap1011B0S00G0B0_fin

private theorem ownCap1011B0S00G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨1, 1⟩ ⟨401, 400⟩ ⟨23, 10⟩ ⟨1998334259, 2000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2307765078666361335⟩ ownCap1011B0S00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S00G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S00G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S00G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip00_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip00 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip00_head ownCap1011B0Strip00_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S00G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S00G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip01_dbase :
    computeStripDBaseHi ownCap1011B0Strip01.rhoLo ownCap1011B0Strip01.rhoHi ownCap1011B0Strip01.R
      ownCap1011B0Strip01.bRhoHiHi ownCap1011B0Strip01.bRhoLoHi ownCap1011B0Strip01.sRhoLo = some ⟨false, 2309688214748970390⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip01_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip01 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S01G0_head :
    checkSupportHGroupHeader ⟨201, 200⟩ ownCap1011B0S01G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S01G0B0_bds :
    computeSubcellBounds ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ⟨199667036831, 200000000000⟩ ⟨false, 2309688214748970390⟩
      ⟨200, 201⟩ ⟨1, 1⟩ ownCap1011B0S01G0B0 =
      some (⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩, ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩, ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩, ⟨⟨false, 22203394517599104⟩, ⟨false, 22203394517599104⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S01G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c
      ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 22203394517599104⟩, ⟨false, 22203394517599104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S01G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 865469885593401⟩, ⟨false, 94376189743175823⟩), (⟨false, 924131594680520⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S01G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c
      ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 22203394517599104⟩, ⟨false, 22203394517599104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S01G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 3758834729529617⟩, ⟨false, 34165297818867432⟩), (⟨false, 3645471300865610⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S01G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c
      ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 22203394517599104⟩, ⟨false, 22203394517599104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S01G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2183814892519982⟩, ⟨false, 4585195693079915⟩), (⟨false, 1771242739310544⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S01G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c
      ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S01G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 123331301164767⟩, ⟨false, 67368757258131⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S01G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c
      ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S01G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 248347265191316⟩, ⟨false, 158337908666027⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S01G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c
      ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S01G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1416439625594252⟩, ⟨false, 1112411623010720⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S01G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c
      ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S01G0B0.highPanels =
      [some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3032306134119568⟩, ⟨false, 2683658556360129⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S01G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c
      ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S01G0B0.highPanels =
      [some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4021959190754915⟩, ⟨false, 3827319491965251⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S01G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c
      ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S01G0B0.highPanels =
      [some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2495362954873974⟩, ⟨false, 2467282997637838⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S01G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c
      ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S01G0B0.highPanels =
      [some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S01G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ⟨199667036831, 200000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨200, 201⟩ ⟨1, 1⟩ ownCap1011B0S01G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 865469885593401⟩, ⟨false, 94376189743175823⟩), (⟨false, 924131594680520⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 3758834729529617⟩, ⟨false, 34165297818867432⟩), (⟨false, 3645471300865610⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2183814892519982⟩, ⟨false, 4585195693079915⟩), (⟨false, 1771242739310544⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 123331301164767⟩, ⟨false, 67368757258131⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 248347265191316⟩, ⟨false, 158337908666027⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1416439625594252⟩, ⟨false, 1112411623010720⟩]⟩,
      some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3032306134119568⟩, ⟨false, 2683658556360129⟩]⟩,
      some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4021959190754915⟩, ⟨false, 3827319491965251⟩]⟩,
      some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2495362954873974⟩, ⟨false, 2467282997637838⟩]⟩,
      some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S01G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ⟨199667036831, 200000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2309688214748970390⟩ ⟨200, 201⟩ ⟨1, 1⟩ ownCap1011B0S01G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S01G0B0_bds ownCap1011B0Sl00_a0_eq ownCap1011B0Sl00_endN_eq ownCap1011B0Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 22203394517599104⟩, ⟨false, 22203394517599104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S01G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S01G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 22203394517599104⟩, ⟨false, 22203394517599104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S01G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S01G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 22203394517599104⟩, ⟨false, 22203394517599104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S01G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S01G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 22203394517599104⟩, ⟨false, 22203394517599104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S01G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S01G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S01G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S01G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S01G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S01G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S01G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S01G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S01G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S01G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S01G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S01G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S01G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S01G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S01G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ownCap1011B0S01G0B0.c ⟨⟨false, 2309688214748970390⟩, ⟨false, 2309688214748970390⟩⟩ ⟨⟨false, 1175341710294647983⟩, ⟨false, 1175341710294647983⟩⟩ ⟨⟨false, 427601294740584⟩, ⟨false, 427601294740584⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S01G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S01G0B0_fin

private theorem ownCap1011B0S01G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨401, 400⟩ ⟨201, 200⟩ ⟨23, 10⟩ ⟨199667036831, 200000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2309688214748970390⟩ ownCap1011B0S01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S01G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S01G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S01G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip01_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip01 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip01_head ownCap1011B0Strip01_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S01G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S01G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip02_dbase :
    computeStripDBaseHi ownCap1011B0Strip02.rhoLo ownCap1011B0Strip02.rhoHi ownCap1011B0Strip02.R
      ownCap1011B0Strip02.bRhoHiHi ownCap1011B0Strip02.bRhoLoHi ownCap1011B0Strip02.sRhoLo = some ⟨false, 2311612416570312795⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip02_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip02 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S02G0_head :
    checkSupportHGroupHeader ⟨403, 400⟩ ownCap1011B0S02G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S02G0B0_bds :
    computeSubcellBounds ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ⟨997504163191, 1000000000000⟩ ⟨false, 2311612416570312795⟩
      ⟨400, 403⟩ ⟨1, 1⟩ ownCap1011B0S02G0B0 =
      some (⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩, ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩, ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩, ⟨⟨false, 27202931470677403⟩, ⟨false, 27202931470677403⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S02G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c
      ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 27202931470677403⟩, ⟨false, 27202931470677403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S02G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 969185546068504⟩, ⟨false, 94376189743175823⟩), (⟨false, 1035266704208423⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S02G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c
      ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 27202931470677403⟩, ⟨false, 27202931470677403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S02G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 3951890151748583⟩, ⟨false, 34165297818867432⟩), (⟨false, 3834869963312452⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S02G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c
      ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 27202931470677403⟩, ⟨false, 27202931470677403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S02G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2244340683059677⟩, ⟨false, 4585195693079915⟩), (⟨false, 1820713479438145⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S02G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c
      ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S02G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 124724940231675⟩, ⟨false, 68178975468226⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S02G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c
      ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S02G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 258551992181503⟩, ⟨false, 165119130287038⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S02G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c
      ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S02G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1446996757315049⟩, ⟨false, 1138667306621413⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S02G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c
      ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S02G0B0.highPanels =
      [some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3074524275254915⟩, ⟨false, 2724638396934003⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S02G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c
      ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S02G0B0.highPanels =
      [some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4055565802564110⟩, ⟨false, 3862406172376465⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S02G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c
      ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S02G0B0.highPanels =
      [some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2504596757839535⟩, ⟨false, 2477303779413982⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S02G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c
      ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S02G0B0.highPanels =
      [some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S02G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ⟨997504163191, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨400, 403⟩ ⟨1, 1⟩ ownCap1011B0S02G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 969185546068504⟩, ⟨false, 94376189743175823⟩), (⟨false, 1035266704208423⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 3951890151748583⟩, ⟨false, 34165297818867432⟩), (⟨false, 3834869963312452⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2244340683059677⟩, ⟨false, 4585195693079915⟩), (⟨false, 1820713479438145⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 124724940231675⟩, ⟨false, 68178975468226⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 258551992181503⟩, ⟨false, 165119130287038⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1446996757315049⟩, ⟨false, 1138667306621413⟩]⟩,
      some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3074524275254915⟩, ⟨false, 2724638396934003⟩]⟩,
      some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4055565802564110⟩, ⟨false, 3862406172376465⟩]⟩,
      some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2504596757839535⟩, ⟨false, 2477303779413982⟩]⟩,
      some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S02G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ⟨997504163191, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2311612416570312795⟩ ⟨400, 403⟩ ⟨1, 1⟩ ownCap1011B0S02G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S02G0B0_bds ownCap1011B0Sl00_a0_eq ownCap1011B0Sl00_endN_eq ownCap1011B0Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 27202931470677403⟩, ⟨false, 27202931470677403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S02G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S02G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 27202931470677403⟩, ⟨false, 27202931470677403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S02G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S02G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 27202931470677403⟩, ⟨false, 27202931470677403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S02G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S02G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 27202931470677403⟩, ⟨false, 27202931470677403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S02G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S02G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S02G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S02G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S02G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S02G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S02G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S02G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S02G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S02G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S02G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S02G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S02G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S02G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S02G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ownCap1011B0S02G0B0.c ⟨⟨false, 2311612416570312795⟩, ⟨false, 2311612416570312795⟩⟩ ⟨⟨false, 1186551813138548489⟩, ⟨false, 1186551813138548489⟩⟩ ⟨⟨false, 641847235602319⟩, ⟨false, 641847235602319⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S02G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S02G0B0_fin

private theorem ownCap1011B0S02G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨201, 200⟩ ⟨403, 400⟩ ⟨23, 10⟩ ⟨997504163191, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2311612416570312795⟩ ownCap1011B0S02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S02G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S02G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S02G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip02_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip02 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip02_head ownCap1011B0Strip02_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S02G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S02G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip03_dbase :
    computeStripDBaseHi ownCap1011B0Strip03.rhoLo ownCap1011B0Strip03.rhoHi ownCap1011B0Strip03.R
      ownCap1011B0Strip03.bRhoHiHi ownCap1011B0Strip03.bRhoLoHi ownCap1011B0Strip03.sRhoLo = some ⟨false, 2313537683238027305⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip03_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip03 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S03G0_head :
    checkSupportHGroupHeader ⟨101, 100⟩ ownCap1011B0S03G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S03G0B0_bds :
    computeSubcellBounds ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ⟨498337032917, 500000000000⟩ ⟨false, 2313537683238027305⟩
      ⟨100, 101⟩ ⟨1, 1⟩ ownCap1011B0S03G0B0 =
      some (⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩, ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩, ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩, ⟨⟨false, 31422138613470771⟩, ⟨false, 31422138613470771⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S03G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c
      ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 31422138613470771⟩, ⟨false, 31422138613470771⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S03G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1062163448724138⟩, ⟨false, 94376189743175823⟩), (⟨false, 1134866922886207⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S03G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c
      ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 31422138613470771⟩, ⟨false, 31422138613470771⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S03G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4135666552325377⟩, ⟨false, 34165297818867432⟩), (⟨false, 4015069065105373⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S03G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c
      ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 31422138613470771⟩, ⟨false, 31422138613470771⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S03G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2303427123219858⟩, ⟨false, 4585195693079915⟩), (⟨false, 1868992571781293⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S03G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c
      ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S03G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 126137344015766⟩, ⟨false, 69000253203106⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S03G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c
      ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S03G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 266472110611093⟩, ⟨false, 170779685370446⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S03G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c
      ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S03G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1477985153678291⟩, ⟨false, 1165347203156583⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S03G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c
      ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S03G0B0.highPanels =
      [some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3116996926504032⟩, ⟨false, 2765920414061904⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S03G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c
      ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S03G0B0.highPanels =
      [some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4089110516898180⟩, ⟨false, 3897456520940324⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S03G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c
      ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S03G0B0.highPanels =
      [some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2513683806953241⟩, ⟨false, 2487168887897199⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S03G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c
      ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S03G0B0.highPanels =
      [some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S03G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ⟨498337032917, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨100, 101⟩ ⟨1, 1⟩ ownCap1011B0S03G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1062163448724138⟩, ⟨false, 94376189743175823⟩), (⟨false, 1134866922886207⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4135666552325377⟩, ⟨false, 34165297818867432⟩), (⟨false, 4015069065105373⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2303427123219858⟩, ⟨false, 4585195693079915⟩), (⟨false, 1868992571781293⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 126137344015766⟩, ⟨false, 69000253203106⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 266472110611093⟩, ⟨false, 170779685370446⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1477985153678291⟩, ⟨false, 1165347203156583⟩]⟩,
      some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3116996926504032⟩, ⟨false, 2765920414061904⟩]⟩,
      some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4089110516898180⟩, ⟨false, 3897456520940324⟩]⟩,
      some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2513683806953241⟩, ⟨false, 2487168887897199⟩]⟩,
      some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S03G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ⟨498337032917, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2313537683238027305⟩ ⟨100, 101⟩ ⟨1, 1⟩ ownCap1011B0S03G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S03G0B0_bds ownCap1011B0Sl00_a0_eq ownCap1011B0Sl00_endN_eq ownCap1011B0Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 31422138613470771⟩, ⟨false, 31422138613470771⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S03G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S03G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 31422138613470771⟩, ⟨false, 31422138613470771⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S03G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S03G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 31422138613470771⟩, ⟨false, 31422138613470771⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S03G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S03G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 31422138613470771⟩, ⟨false, 31422138613470771⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S03G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S03G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S03G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S03G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S03G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S03G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S03G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S03G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S03G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S03G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S03G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S03G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S03G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S03G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S03G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ownCap1011B0S03G0B0.c ⟨⟨false, 2313537683238027305⟩, ⟨false, 2313537683238027305⟩⟩ ⟨⟨false, 1197761915982448990⟩, ⟨false, 1197761915982448990⟩⟩ ⟨⟨false, 856390301593744⟩, ⟨false, 856390301593744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S03G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S03G0B0_fin

private theorem ownCap1011B0S03G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨403, 400⟩ ⟨101, 100⟩ ⟨23, 10⟩ ⟨498337032917, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2313537683238027305⟩ ownCap1011B0S03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S03G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S03G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S03G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip03_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip03 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip03_head ownCap1011B0Strip03_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S03G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S03G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip04_dbase :
    computeStripDBaseHi ownCap1011B0Strip04.rhoLo ownCap1011B0Strip04.rhoHi ownCap1011B0Strip04.R
      ownCap1011B0Strip04.bRhoHiHi ownCap1011B0Strip04.bRhoLoHi ownCap1011B0Strip04.sRhoLo = some ⟨false, 2314500715610122981⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip04_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip04 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S04G0_head :
    checkSupportHGroupHeader ⟨809, 800⟩ ownCap1011B0S04G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S04G0B0_bds :
    computeSubcellBounds ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ⟨498129681633, 500000000000⟩ ⟨false, 2314500715610122981⟩
      ⟨800, 809⟩ ⟨1, 1⟩ ownCap1011B0S04G0B0 =
      some (⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩, ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩, ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩, ⟨⟨false, 33333991418631049⟩, ⟨false, 33333991418631049⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S04G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c
      ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 33333991418631049⟩, ⟨false, 33333991418631049⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S04G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1105151288157466⟩, ⟨false, 94376189743175823⟩), (⟨false, 1180914707194431⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S04G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c
      ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 33333991418631049⟩, ⟨false, 33333991418631049⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S04G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4224188583347669⟩, ⟨false, 34165297818867432⟩), (⟨false, 4101820406153044⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S04G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c
      ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 33333991418631049⟩, ⟨false, 33333991418631049⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S04G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2332466143114147⟩, ⟨false, 4585195693079915⟩), (⟨false, 1892714852619466⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S04G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c
      ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S04G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 126850333238341⟩, ⟨false, 69414942488113⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S04G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c
      ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S04G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 271539490031360⟩, ⟨false, 174201532510542⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S04G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c
      ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S04G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1493641607137111⟩, ⟨false, 1178847072272452⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S04G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c
      ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S04G0B0.highPanels =
      [some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3138327658660294⟩, ⟨false, 2786673829279774⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S04G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c
      ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S04G0B0.highPanels =
      [some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4105858297959041⟩, ⟨false, 3914966529905554⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S04G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c
      ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S04G0B0.highPanels =
      [some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2518171949485860⟩, ⟨false, 2492042628541247⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S04G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c
      ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S04G0B0.highPanels =
      [some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S04G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ⟨498129681633, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨800, 809⟩ ⟨1, 1⟩ ownCap1011B0S04G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1105151288157466⟩, ⟨false, 94376189743175823⟩), (⟨false, 1180914707194431⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4224188583347669⟩, ⟨false, 34165297818867432⟩), (⟨false, 4101820406153044⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2332466143114147⟩, ⟨false, 4585195693079915⟩), (⟨false, 1892714852619466⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 126850333238341⟩, ⟨false, 69414942488113⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 271539490031360⟩, ⟨false, 174201532510542⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1493641607137111⟩, ⟨false, 1178847072272452⟩]⟩,
      some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3138327658660294⟩, ⟨false, 2786673829279774⟩]⟩,
      some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4105858297959041⟩, ⟨false, 3914966529905554⟩]⟩,
      some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2518171949485860⟩, ⟨false, 2492042628541247⟩]⟩,
      some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S04G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ⟨498129681633, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2314500715610122981⟩ ⟨800, 809⟩ ⟨1, 1⟩ ownCap1011B0S04G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S04G0B0_bds ownCap1011B0Sl00_a0_eq ownCap1011B0Sl00_endN_eq ownCap1011B0Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 33333991418631049⟩, ⟨false, 33333991418631049⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S04G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S04G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 33333991418631049⟩, ⟨false, 33333991418631049⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S04G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S04G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 33333991418631049⟩, ⟨false, 33333991418631049⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S04G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S04G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 33333991418631049⟩, ⟨false, 33333991418631049⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S04G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S04G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S04G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S04G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S04G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S04G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S04G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S04G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S04G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S04G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S04G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S04G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S04G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S04G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S04G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ownCap1011B0S04G0B0.c ⟨⟨false, 2314500715610122981⟩, ⟨false, 2314500715610122981⟩⟩ ⟨⟨false, 1203366967404399243⟩, ⟨false, 1203366967404399243⟩⟩ ⟨⟨false, 963773318007698⟩, ⟨false, 963773318007698⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S04G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S04G0B0_fin

private theorem ownCap1011B0S04G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨101, 100⟩ ⟨809, 800⟩ ⟨23, 10⟩ ⟨498129681633, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2314500715610122981⟩ ownCap1011B0S04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S04G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S04G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S04G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip04_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip04 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip04_head ownCap1011B0Strip04_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S04G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S04G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip05_dbase :
    computeStripDBaseHi ownCap1011B0Strip05.rhoLo ownCap1011B0Strip05.rhoHi ownCap1011B0Strip05.R
      ownCap1011B0Strip05.bRhoHiHi ownCap1011B0Strip05.bRhoLoHi ownCap1011B0Strip05.sRhoLo = some ⟨false, 2315464013859752677⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip05_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip05 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S05G0_head :
    checkSupportHGroupHeader ⟨81, 80⟩ ownCap1011B0S05G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S05G0B0_bds :
    computeSubcellBounds ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ⟨99584489131, 100000000000⟩ ⟨false, 2315464013859752677⟩
      ⟨80, 81⟩ ⟨1, 1⟩ ownCap1011B0S05G0B0 =
      some (⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩, ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩, ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩, ⟨⟨false, 35143205576760351⟩, ⟨false, 35143205576760351⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S05G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c
      ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 35143205576760351⟩, ⟨false, 35143205576760351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S05G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1146921409193552⟩, ⟨false, 94376189743175823⟩), (⟨false, 1225654304197544⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S05G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c
      ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 35143205576760351⟩, ⟨false, 35143205576760351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S05G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4310777847439995⟩, ⟨false, 34165297818867432⟩), (⟨false, 4186657709303612⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S05G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c
      ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 35143205576760351⟩, ⟨false, 35143205576760351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S05G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2361186204906174⟩, ⟨false, 4585195693079915⟩), (⟨false, 1916173247176326⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S05G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c
      ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S05G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 127567997272475⟩, ⟨false, 69832446497348⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S05G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c
      ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S05G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 276726837591743⟩, ⟨false, 177701843843310⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S05G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c
      ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S05G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1509406498362136⟩, ⟨false, 1192453989608693⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S05G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c
      ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S05G0B0.highPanels =
      [some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3159720769048060⟩, ⟨false, 2807501687555579⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S05G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c
      ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S05G0B0.highPanels =
      [some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4122588967951242⟩, ⟨false, 3932465606574601⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S05G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c
      ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S05G0B0.highPanels =
      [some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2522622988070017⟩, ⟨false, 2496876931832914⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S05G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c
      ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S05G0B0.highPanels =
      [some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S05G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ⟨99584489131, 100000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨80, 81⟩ ⟨1, 1⟩ ownCap1011B0S05G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1146921409193552⟩, ⟨false, 94376189743175823⟩), (⟨false, 1225654304197544⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4310777847439995⟩, ⟨false, 34165297818867432⟩), (⟨false, 4186657709303612⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2361186204906174⟩, ⟨false, 4585195693079915⟩), (⟨false, 1916173247176326⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 127567997272475⟩, ⟨false, 69832446497348⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 276726837591743⟩, ⟨false, 177701843843310⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1509406498362136⟩, ⟨false, 1192453989608693⟩]⟩,
      some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3159720769048060⟩, ⟨false, 2807501687555579⟩]⟩,
      some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4122588967951242⟩, ⟨false, 3932465606574601⟩]⟩,
      some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2522622988070017⟩, ⟨false, 2496876931832914⟩]⟩,
      some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S05G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ⟨99584489131, 100000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2315464013859752677⟩ ⟨80, 81⟩ ⟨1, 1⟩ ownCap1011B0S05G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S05G0B0_bds ownCap1011B0Sl00_a0_eq ownCap1011B0Sl00_endN_eq ownCap1011B0Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 35143205576760351⟩, ⟨false, 35143205576760351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S05G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S05G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 35143205576760351⟩, ⟨false, 35143205576760351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S05G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S05G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 35143205576760351⟩, ⟨false, 35143205576760351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S05G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S05G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 35143205576760351⟩, ⟨false, 35143205576760351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S05G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S05G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S05G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S05G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S05G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S05G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S05G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S05G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S05G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S05G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S05G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S05G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S05G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S05G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S05G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ownCap1011B0S05G0B0.c ⟨⟨false, 2315464013859752677⟩, ⟨false, 2315464013859752677⟩⟩ ⟨⟨false, 1208972018826349496⟩, ⟨false, 1208972018826349496⟩⟩ ⟨⟨false, 1071230689405518⟩, ⟨false, 1071230689405518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S05G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S05G0B0_fin

private theorem ownCap1011B0S05G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨809, 800⟩ ⟨81, 80⟩ ⟨23, 10⟩ ⟨99584489131, 100000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2315464013859752677⟩ ownCap1011B0S05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S05G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S05G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S05G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip05_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip05 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip05_head ownCap1011B0Strip05_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S05G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S05G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip06_dbase :
    computeStripDBaseHi ownCap1011B0Strip06.rhoLo ownCap1011B0Strip06.rhoHi ownCap1011B0Strip06.R
      ownCap1011B0Strip06.bRhoHiHi ownCap1011B0Strip06.bRhoLoHi ownCap1011B0Strip06.sRhoLo = some ⟨false, 2316427577872777164⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip06_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip06 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S06G0_head :
    checkSupportHGroupHeader ⟨811, 800⟩ ownCap1011B0S06G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S06G0B0_bds :
    computeSubcellBounds ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ⟨995430649867, 1000000000000⟩ ⟨false, 2316427577872777164⟩
      ⟨800, 811⟩ ⟨1, 1⟩ ownCap1011B0S06G0B0 =
      some (⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩, ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩, ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩, ⟨⟨false, 36864896126746719⟩, ⟨false, 36864896126746719⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S06G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c
      ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 36864896126746719⟩, ⟨false, 36864896126746719⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S06G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1187226076381288⟩, ⟨false, 94376189743175823⟩), (⟨false, 1268816925149100⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S06G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c
      ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 36864896126746719⟩, ⟨false, 36864896126746719⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S06G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4395489274610699⟩, ⟨false, 34165297818867432⟩), (⟨false, 4269634692803674⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S06G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c
      ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 36864896126746719⟩, ⟨false, 36864896126746719⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S06G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2389599208000601⟩, ⟨false, 4585195693079915⟩), (⟨false, 1939377651492180⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S06G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c
      ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S06G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 128290108197478⟩, ⟨false, 70252622088964⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S06G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c
      ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S06G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 282039938353283⟩, ⟨false, 181284328393911⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S06G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c
      ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S06G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1525280029051223⟩, ⟨false, 1206168282070554⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S06G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c
      ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S06G0B0.highPanels =
      [some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3181175833286127⟩, ⟨false, 2828403611790911⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S06G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c
      ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S06G0B0.highPanels =
      [some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4139301982093558⟩, ⟨false, 3949953134206283⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S06G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c
      ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S06G0B0.highPanels =
      [some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2527036788067234⟩, ⟨false, 2501671629243592⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S06G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c
      ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S06G0B0.highPanels =
      [some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S06G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ⟨995430649867, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨800, 811⟩ ⟨1, 1⟩ ownCap1011B0S06G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1187226076381288⟩, ⟨false, 94376189743175823⟩), (⟨false, 1268816925149100⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4395489274610699⟩, ⟨false, 34165297818867432⟩), (⟨false, 4269634692803674⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2389599208000601⟩, ⟨false, 4585195693079915⟩), (⟨false, 1939377651492180⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 128290108197478⟩, ⟨false, 70252622088964⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 282039938353283⟩, ⟨false, 181284328393911⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1525280029051223⟩, ⟨false, 1206168282070554⟩]⟩,
      some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3181175833286127⟩, ⟨false, 2828403611790911⟩]⟩,
      some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4139301982093558⟩, ⟨false, 3949953134206283⟩]⟩,
      some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2527036788067234⟩, ⟨false, 2501671629243592⟩]⟩,
      some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S06G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ⟨995430649867, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2316427577872777164⟩ ⟨800, 811⟩ ⟨1, 1⟩ ownCap1011B0S06G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S06G0B0_bds ownCap1011B0Sl00_a0_eq ownCap1011B0Sl00_endN_eq ownCap1011B0Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 36864896126746719⟩, ⟨false, 36864896126746719⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S06G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S06G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 36864896126746719⟩, ⟨false, 36864896126746719⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S06G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S06G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 36864896126746719⟩, ⟨false, 36864896126746719⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S06G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S06G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 36864896126746719⟩, ⟨false, 36864896126746719⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S06G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S06G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S06G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S06G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S06G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S06G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S06G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S06G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S06G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S06G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S06G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S06G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S06G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S06G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S06G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ownCap1011B0S06G0B0.c ⟨⟨false, 2316427577872777164⟩, ⟨false, 2316427577872777164⟩⟩ ⟨⟨false, 1214577070248299744⟩, ⟨false, 1214577070248299744⟩⟩ ⟨⟨false, 1178762440465762⟩, ⟨false, 1178762440465762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S06G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S06G0B0_fin

private theorem ownCap1011B0S06G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨81, 80⟩ ⟨811, 800⟩ ⟨23, 10⟩ ⟨995430649867, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2316427577872777164⟩ ownCap1011B0S06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S06G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S06G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S06G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip06_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip06 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip06_head ownCap1011B0Strip06_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S06G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S06G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip07_dbase :
    computeStripDBaseHi ownCap1011B0Strip07.rhoLo ownCap1011B0Strip07.rhoHi ownCap1011B0Strip07.R
      ownCap1011B0Strip07.bRhoHiHi ownCap1011B0Strip07.bRhoLoHi ownCap1011B0Strip07.sRhoLo = some ⟨false, 2317391407539668900⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip07_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip07 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S07G0_head :
    checkSupportHGroupHeader ⟨203, 200⟩ ownCap1011B0S07G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S07G0B0_bds :
    computeSubcellBounds ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ⟨497508319421, 500000000000⟩ ⟨false, 2317391407539668900⟩
      ⟨200, 203⟩ ⟨1, 1⟩ ownCap1011B0S07G0B0 =
      some (⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩, ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩, ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩, ⟨⟨false, 38510803895896031⟩, ⟨false, 38510803895896031⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S07G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c
      ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 38510803895896031⟩, ⟨false, 38510803895896031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S07G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1226210206043449⟩, ⟨false, 94376189743175823⟩), (⟨false, 1310561370683261⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S07G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c
      ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 38510803895896031⟩, ⟨false, 38510803895896031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S07G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4478432239333008⟩, ⟨false, 34165297818867432⟩), (⟨false, 4350861453930335⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S07G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c
      ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 38510803895896031⟩, ⟨false, 38510803895896031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S07G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2417716345225084⟩, ⟨false, 4585195693079915⟩), (⟨false, 1962337370638436⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S07G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c
      ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S07G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 129016668441233⟩, ⟨false, 70675474507769⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S07G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c
      ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S07G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 287484895198086⟩, ⟨false, 184952935958263⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S07G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c
      ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S07G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1541262403846776⟩, ⟨false, 1219990279503172⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S07G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c
      ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S07G0B0.highPanels =
      [some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3202692423344861⟩, ⟨false, 2849379220208756⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S07G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c
      ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S07G0B0.highPanels =
      [some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4155996796140109⟩, ⟨false, 3967428496094693⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S07G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c
      ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S07G0B0.highPanels =
      [some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2531413216726577⟩, ⟨false, 2506426554439458⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S07G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c
      ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S07G0B0.highPanels =
      [some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S07G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ⟨497508319421, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨200, 203⟩ ⟨1, 1⟩ ownCap1011B0S07G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1226210206043449⟩, ⟨false, 94376189743175823⟩), (⟨false, 1310561370683261⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4478432239333008⟩, ⟨false, 34165297818867432⟩), (⟨false, 4350861453930335⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2417716345225084⟩, ⟨false, 4585195693079915⟩), (⟨false, 1962337370638436⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 129016668441233⟩, ⟨false, 70675474507769⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 287484895198086⟩, ⟨false, 184952935958263⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1541262403846776⟩, ⟨false, 1219990279503172⟩]⟩,
      some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3202692423344861⟩, ⟨false, 2849379220208756⟩]⟩,
      some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4155996796140109⟩, ⟨false, 3967428496094693⟩]⟩,
      some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2531413216726577⟩, ⟨false, 2506426554439458⟩]⟩,
      some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S07G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ⟨497508319421, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2317391407539668900⟩ ⟨200, 203⟩ ⟨1, 1⟩ ownCap1011B0S07G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S07G0B0_bds ownCap1011B0Sl00_a0_eq ownCap1011B0Sl00_endN_eq ownCap1011B0Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 38510803895896031⟩, ⟨false, 38510803895896031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S07G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S07G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 38510803895896031⟩, ⟨false, 38510803895896031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S07G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S07G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 38510803895896031⟩, ⟨false, 38510803895896031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S07G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S07G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 38510803895896031⟩, ⟨false, 38510803895896031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S07G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S07G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S07G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S07G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S07G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S07G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S07G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S07G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S07G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S07G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S07G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S07G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S07G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S07G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S07G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ownCap1011B0S07G0B0.c ⟨⟨false, 2317391407539668900⟩, ⟨false, 2317391407539668900⟩⟩ ⟨⟨false, 1220182121670249997⟩, ⟨false, 1220182121670249997⟩⟩ ⟨⟨false, 1286368595591337⟩, ⟨false, 1286368595591337⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S07G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S07G0B0_fin

private theorem ownCap1011B0S07G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨811, 800⟩ ⟨203, 200⟩ ⟨23, 10⟩ ⟨497508319421, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2317391407539668900⟩ ownCap1011B0S07G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S07G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S07G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S07G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip07_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip07 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip07_head ownCap1011B0Strip07_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S07G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S07G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip08_dbase :
    computeStripDBaseHi ownCap1011B0Strip08.rhoLo ownCap1011B0Strip08.rhoHi ownCap1011B0Strip08.R
      ownCap1011B0Strip08.bRhoHiHi ownCap1011B0Strip08.bRhoLoHi ownCap1011B0Strip08.sRhoLo = some ⟨false, 2318355502748594498⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip08_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip08 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S08G0_head :
    checkSupportHGroupHeader ⟨813, 800⟩ ownCap1011B0S08G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S08G0B0_bds :
    computeSubcellBounds ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ⟨497301429069, 500000000000⟩ ⟨false, 2318355502748594498⟩
      ⟨800, 813⟩ ⟨1, 1⟩ ownCap1011B0S08G0B0 =
      some (⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩, ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩, ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩, ⟨⟨false, 40090264120925922⟩, ⟨false, 40090264120925922⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S08G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c
      ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 40090264120925922⟩, ⟨false, 40090264120925922⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S08G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1263999321416226⟩, ⟨false, 94376189743175823⟩), (⟨false, 1351023694145532⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S08G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c
      ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 40090264120925922⟩, ⟨false, 40090264120925922⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S08G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4559707396927975⟩, ⟨false, 34165297818867432⟩), (⟨false, 4430439920037582⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S08G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c
      ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 40090264120925922⟩, ⟨false, 40090264120925922⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S08G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2445548160765721⟩, ⟨false, 4585195693079915⟩), (⟨false, 1985061167427446⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S08G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c
      ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S08G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 129747689261841⟩, ⟨false, 71101012975531⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S08G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c
      ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S08G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 293068139246946⟩, ⟨false, 188711868157878⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S08G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c
      ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S08G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1557353816193656⟩, ⟨false, 1233920301448208⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S08G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c
      ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S08G0B0.highPanels =
      [some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3224270107412650⟩, ⟨false, 2870428126219729⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S08G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c
      ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S08G0B0.highPanels =
      [some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4172672866291453⟩, ⟨false, 3984891075482981⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S08G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c
      ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S08G0B0.highPanels =
      [some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2535752143157559⟩, ⟨false, 2511141543254524⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S08G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c
      ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S08G0B0.highPanels =
      [some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S08G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ⟨497301429069, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨800, 813⟩ ⟨1, 1⟩ ownCap1011B0S08G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1263999321416226⟩, ⟨false, 94376189743175823⟩), (⟨false, 1351023694145532⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4559707396927975⟩, ⟨false, 34165297818867432⟩), (⟨false, 4430439920037582⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2445548160765721⟩, ⟨false, 4585195693079915⟩), (⟨false, 1985061167427446⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 129747689261841⟩, ⟨false, 71101012975531⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 293068139246946⟩, ⟨false, 188711868157878⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1557353816193656⟩, ⟨false, 1233920301448208⟩]⟩,
      some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3224270107412650⟩, ⟨false, 2870428126219729⟩]⟩,
      some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4172672866291453⟩, ⟨false, 3984891075482981⟩]⟩,
      some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2535752143157559⟩, ⟨false, 2511141543254524⟩]⟩,
      some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S08G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ⟨497301429069, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2318355502748594498⟩ ⟨800, 813⟩ ⟨1, 1⟩ ownCap1011B0S08G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S08G0B0_bds ownCap1011B0Sl00_a0_eq ownCap1011B0Sl00_endN_eq ownCap1011B0Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 40090264120925922⟩, ⟨false, 40090264120925922⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S08G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S08G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 40090264120925922⟩, ⟨false, 40090264120925922⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S08G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S08G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 40090264120925922⟩, ⟨false, 40090264120925922⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S08G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S08G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 40090264120925922⟩, ⟨false, 40090264120925922⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S08G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S08G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S08G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S08G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S08G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S08G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S08G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S08G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S08G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S08G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S08G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S08G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S08G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S08G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S08G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ownCap1011B0S08G0B0.c ⟨⟨false, 2318355502748594498⟩, ⟨false, 2318355502748594498⟩⟩ ⟨⟨false, 1225787173092200250⟩, ⟨false, 1225787173092200250⟩⟩ ⟨⟨false, 1394049179292284⟩, ⟨false, 1394049179292284⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S08G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S08G0B0_fin

private theorem ownCap1011B0S08G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨203, 200⟩ ⟨813, 800⟩ ⟨23, 10⟩ ⟨497301429069, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2318355502748594498⟩ ownCap1011B0S08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S08G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S08G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S08G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip08_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip08 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip08_head ownCap1011B0Strip08_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S08G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S08G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip09_dbase :
    computeStripDBaseHi ownCap1011B0Strip09.rhoLo ownCap1011B0Strip09.rhoHi ownCap1011B0Strip09.R
      ownCap1011B0Strip09.bRhoHiHi ownCap1011B0Strip09.bRhoLoHi ownCap1011B0Strip09.sRhoLo = some ⟨false, 2319319863385414731⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip09_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip09 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S09G0_head :
    checkSupportHGroupHeader ⟨407, 400⟩ ownCap1011B0S09G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S09G0B0_bds :
    computeSubcellBounds ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ⟨124273663457, 125000000000⟩ ⟨false, 2319319863385414731⟩
      ⟨400, 407⟩ ⟨1, 1⟩ ownCap1011B0S09G0B0 =
      some (⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩, ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩, ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩, ⟨⟨false, 41610844458500406⟩, ⟨false, 41610844458500406⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S09G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c
      ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 41610844458500406⟩, ⟨false, 41610844458500406⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S09G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1300700696496764⟩, ⟨false, 94376189743175823⟩), (⟨false, 1390319537947142⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S09G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c
      ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 41610844458500406⟩, ⟨false, 41610844458500406⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S09G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4639398370714209⟩, ⟨false, 34165297818867432⟩), (⟨false, 4508455082833096⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S09G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c
      ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 41610844458500406⟩, ⟨false, 41610844458500406⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S09G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2473104602005629⟩, ⟨false, 4585195693079915⟩), (⟨false, 2007557305974867⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S09G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c
      ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S09G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 130483188202877⟩, ⟨false, 71529249534022⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S09G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c
      ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S09G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 298796440402700⟩, ⟨false, 192565589753098⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S09G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c
      ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S09G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1573554455441219⟩, ⟨false, 1247958663767036⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S09G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c
      ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S09G0B0.highPanels =
      [some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3245908535158182⟩, ⟨false, 2891549938437517⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S09G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c
      ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S09G0B0.highPanels =
      [some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4189329649226003⟩, ⟨false, 4002340255603022⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S09G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c
      ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S09G0B0.highPanels =
      [some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2540053438335310⟩, ⟨false, 2515816433698637⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S09G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c
      ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S09G0B0.highPanels =
      [some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S09G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ⟨124273663457, 125000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨400, 407⟩ ⟨1, 1⟩ ownCap1011B0S09G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1300700696496764⟩, ⟨false, 94376189743175823⟩), (⟨false, 1390319537947142⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4639398370714209⟩, ⟨false, 34165297818867432⟩), (⟨false, 4508455082833096⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2473104602005629⟩, ⟨false, 4585195693079915⟩), (⟨false, 2007557305974867⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 130483188202877⟩, ⟨false, 71529249534022⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 298796440402700⟩, ⟨false, 192565589753098⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1573554455441219⟩, ⟨false, 1247958663767036⟩]⟩,
      some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3245908535158182⟩, ⟨false, 2891549938437517⟩]⟩,
      some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4189329649226003⟩, ⟨false, 4002340255603022⟩]⟩,
      some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2540053438335310⟩, ⟨false, 2515816433698637⟩]⟩,
      some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S09G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ⟨124273663457, 125000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2319319863385414731⟩ ⟨400, 407⟩ ⟨1, 1⟩ ownCap1011B0S09G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S09G0B0_bds ownCap1011B0Sl00_a0_eq ownCap1011B0Sl00_endN_eq ownCap1011B0Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 41610844458500406⟩, ⟨false, 41610844458500406⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S09G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S09G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 41610844458500406⟩, ⟨false, 41610844458500406⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S09G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S09G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 41610844458500406⟩, ⟨false, 41610844458500406⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S09G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S09G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 41610844458500406⟩, ⟨false, 41610844458500406⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S09G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S09G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S09G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S09G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S09G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S09G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S09G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S09G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S09G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S09G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S09G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S09G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S09G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S09G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S09G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ownCap1011B0S09G0B0.c ⟨⟨false, 2319319863385414731⟩, ⟨false, 2319319863385414731⟩⟩ ⟨⟨false, 1231392224514150502⟩, ⟨false, 1231392224514150502⟩⟩ ⟨⟨false, 1501804216185518⟩, ⟨false, 1501804216185518⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S09G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S09G0B0_fin

private theorem ownCap1011B0S09G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨813, 800⟩ ⟨407, 400⟩ ⟨23, 10⟩ ⟨124273663457, 125000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2319319863385414731⟩ ownCap1011B0S09G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S09G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S09G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S09G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip09_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip09 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip09_head ownCap1011B0Strip09_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S09G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S09G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip10_dbase :
    computeStripDBaseHi ownCap1011B0Strip10.rhoLo ownCap1011B0Strip10.rhoHi ownCap1011B0Strip10.R
      ownCap1011B0Strip10.bRhoHiHi ownCap1011B0Strip10.bRhoLoHi ownCap1011B0Strip10.sRhoLo = some ⟨false, 2320284489340602052⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip10_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip10 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S10G0_head :
    checkSupportHGroupHeader ⟨163, 160⟩ ownCap1011B0S10G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S10G0B0_bds :
    computeSubcellBounds ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ⟨993775987301, 1000000000000⟩ ⟨false, 2320284489340602052⟩
      ⟨160, 163⟩ ⟨1, 1⟩ ownCap1011B0S10G0B0 =
      some (⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩, ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩, ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩, ⟨⟨false, 43078780653169524⟩, ⟨false, 43078780653169524⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S10G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c
      ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 43078780653169524⟩, ⟨false, 43078780653169524⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S10G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1336406520268506⟩, ⟨false, 94376189743175823⟩), (⟨false, 1428547560131712⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S10G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c
      ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 43078780653169524⟩, ⟨false, 43078780653169524⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S10G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4717576200576558⟩, ⟨false, 34165297818867432⟩), (⟨false, 4584978907652311⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S10G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c
      ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 43078780653169524⟩, ⟨false, 43078780653169524⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S10G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2500395066022570⟩, ⟨false, 4585195693079915⟩), (⟨false, 2029833590755508⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S10G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c
      ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S10G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 131223187434006⟩, ⟨false, 71960198298597⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S10G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c
      ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S10G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 304676918021207⟩, ⟨false, 196518840216902⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S10G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c
      ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S10G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1589864506938020⟩, ⟨false, 1262105678708090⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S10G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c
      ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S10G0B0.highPanels =
      [some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3267607221706685⟩, ⟨false, 2912744260846937⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S10G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c
      ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S10G0B0.highPanels =
      [some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4205966602250583⟩, ⟨false, 4019775419839954⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S10G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c
      ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S10G0B0.highPanels =
      [some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2544316975136019⟩, ⟨false, 2520451065998374⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S10G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c
      ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S10G0B0.highPanels =
      [some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S10G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ⟨993775987301, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨160, 163⟩ ⟨1, 1⟩ ownCap1011B0S10G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1336406520268506⟩, ⟨false, 94376189743175823⟩), (⟨false, 1428547560131712⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4717576200576558⟩, ⟨false, 34165297818867432⟩), (⟨false, 4584978907652311⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2500395066022570⟩, ⟨false, 4585195693079915⟩), (⟨false, 2029833590755508⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 131223187434006⟩, ⟨false, 71960198298597⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 304676918021207⟩, ⟨false, 196518840216902⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1589864506938020⟩, ⟨false, 1262105678708090⟩]⟩,
      some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3267607221706685⟩, ⟨false, 2912744260846937⟩]⟩,
      some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4205966602250583⟩, ⟨false, 4019775419839954⟩]⟩,
      some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2544316975136019⟩, ⟨false, 2520451065998374⟩]⟩,
      some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S10G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ⟨993775987301, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2320284489340602052⟩ ⟨160, 163⟩ ⟨1, 1⟩ ownCap1011B0S10G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S10G0B0_bds ownCap1011B0Sl00_a0_eq ownCap1011B0Sl00_endN_eq ownCap1011B0Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 43078780653169524⟩, ⟨false, 43078780653169524⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S10G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S10G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 43078780653169524⟩, ⟨false, 43078780653169524⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S10G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S10G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 43078780653169524⟩, ⟨false, 43078780653169524⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S10G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S10G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 43078780653169524⟩, ⟨false, 43078780653169524⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S10G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S10G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S10G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S10G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S10G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S10G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S10G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S10G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S10G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S10G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S10G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S10G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S10G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S10G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S10G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ownCap1011B0S10G0B0.c ⟨⟨false, 2320284489340602052⟩, ⟨false, 2320284489340602052⟩⟩ ⟨⟨false, 1236997275936100751⟩, ⟨false, 1236997275936100751⟩⟩ ⟨⟨false, 1609633730612671⟩, ⟨false, 1609633730612671⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S10G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S10G0B0_fin

private theorem ownCap1011B0S10G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨407, 400⟩ ⟨163, 160⟩ ⟨23, 10⟩ ⟨993775987301, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2320284489340602052⟩ ownCap1011B0S10G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S10G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S10G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S10G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip10_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip10 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip10_head ownCap1011B0Strip10_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S10G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S10G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip11_dbase :
    computeStripDBaseHi ownCap1011B0Strip11.rhoLo ownCap1011B0Strip11.rhoHi ownCap1011B0Strip11.R
      ownCap1011B0Strip11.bRhoHiHi ownCap1011B0Strip11.bRhoLoHi ownCap1011B0Strip11.sRhoLo = some ⟨false, 2321249380500017237⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip11_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip11 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S11G0_head :
    checkSupportHGroupHeader ⟨51, 50⟩ ownCap1011B0S11G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S11G0B0_bds :
    computeSubcellBounds ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ⟨496681448487, 500000000000⟩ ⟨false, 2321249380500017237⟩
      ⟨50, 51⟩ ⟨1, 1⟩ ownCap1011B0S11G0B0 =
      some (⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩, ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩, ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩, ⟨⟨false, 44499283181449270⟩, ⟨false, 44499283181449270⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S11G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c
      ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 44499283181449270⟩, ⟨false, 44499283181449270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S11G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1371196400635205⟩, ⟨false, 94376189743175823⟩), (⟨false, 1465793381987400⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S11G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c
      ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 44499283181449270⟩, ⟨false, 44499283181449270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S11G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4794336850007165⟩, ⟨false, 34165297818867432⟩), (⟨false, 4660108070287087⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S11G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c
      ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 44499283181449270⟩, ⟨false, 44499283181449270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S11G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2527428441702902⟩, ⟨false, 4585195693079915⟩), (⟨false, 2051897401954341⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S11G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c
      ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S11G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 131967712696218⟩, ⟨false, 72393874973773⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S11G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c
      ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S11G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 310717051603118⟩, ⟨false, 200576645492500⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S11G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c
      ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S11G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1606284151855679⟩, ⟨false, 1276361654739509⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S11G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c
      ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S11G0B0.highPanels =
      [some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3289365685441626⟩, ⟨false, 2934010733655699⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S11G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c
      ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S11G0B0.highPanels =
      [some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4222583183172115⟩, ⟨false, 4037195951604660⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S11G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c
      ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S11G0B0.highPanels =
      [some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2548542628300179⟩, ⟨false, 2525045282559480⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S11G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c
      ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S11G0B0.highPanels =
      [some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S11G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ⟨496681448487, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨50, 51⟩ ⟨1, 1⟩ ownCap1011B0S11G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1371196400635205⟩, ⟨false, 94376189743175823⟩), (⟨false, 1465793381987400⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4794336850007165⟩, ⟨false, 34165297818867432⟩), (⟨false, 4660108070287087⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2527428441702902⟩, ⟨false, 4585195693079915⟩), (⟨false, 2051897401954341⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 131967712696218⟩, ⟨false, 72393874973773⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 310717051603118⟩, ⟨false, 200576645492500⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨266517, 327680⟩, [⟨false, 1606284151855679⟩, ⟨false, 1276361654739509⟩]⟩,
      some ⟨⟨266517, 327680⟩, ⟨57121, 65536⟩, [⟨false, 3289365685441626⟩, ⟨false, 2934010733655699⟩]⟩,
      some ⟨⟨57121, 65536⟩, ⟨304693, 327680⟩, [⟨false, 4222583183172115⟩, ⟨false, 4037195951604660⟩]⟩,
      some ⟨⟨304693, 327680⟩, ⟨162487, 163840⟩, [⟨false, 2548542628300179⟩, ⟨false, 2525045282559480⟩]⟩,
      some ⟨⟨162487, 163840⟩, ⟨1023, 1024⟩, [⟨false, 38763230473461⟩, ⟨false, 38763230473461⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S11G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ⟨496681448487, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2321249380500017237⟩ ⟨50, 51⟩ ⟨1, 1⟩ ownCap1011B0S11G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S11G0B0_bds ownCap1011B0Sl00_a0_eq ownCap1011B0Sl00_endN_eq ownCap1011B0Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 44499283181449270⟩, ⟨false, 44499283181449270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S11G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S11G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 44499283181449270⟩, ⟨false, 44499283181449270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S11G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S11G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 44499283181449270⟩, ⟨false, 44499283181449270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S11G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S11G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 44499283181449270⟩, ⟨false, 44499283181449270⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S11G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S11G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S11G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S11G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S11G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S11G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S11G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S11G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S11G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S11G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S11G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S11G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S11G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S11G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S11G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ownCap1011B0S11G0B0.c ⟨⟨false, 2321249380500017237⟩, ⟨false, 2321249380500017237⟩⟩ ⟨⟨false, 1242602327358051004⟩, ⟨false, 1242602327358051004⟩⟩ ⟨⟨false, 1717537747149637⟩, ⟨false, 1717537747149637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S11G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S11G0B0_fin

private theorem ownCap1011B0S11G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨163, 160⟩ ⟨51, 50⟩ ⟨23, 10⟩ ⟨496681448487, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2321249380500017237⟩ ownCap1011B0S11G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S11G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S11G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S11G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip11_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip11 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip11_head ownCap1011B0Strip11_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S11G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S11G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip12_dbase :
    computeStripDBaseHi ownCap1011B0Strip12.rhoLo ownCap1011B0Strip12.rhoHi ownCap1011B0Strip12.R
      ownCap1011B0Strip12.bRhoHiHi ownCap1011B0Strip12.bRhoLoHi ownCap1011B0Strip12.sRhoLo = some ⟨false, 2322214536752979819⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip12_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip12 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S12G0_head :
    checkSupportHGroupHeader ⟨817, 800⟩ ownCap1011B0S12G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S12G0B0_bds :
    computeSubcellBounds ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ⟨992950036579, 1000000000000⟩ ⟨false, 2322214536752979819⟩
      ⟨800, 817⟩ ⟨1, 1⟩ ownCap1011B0S12G0B0 =
      some (⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩, ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩, ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩, ⟨⟨false, 45876758690393278⟩, ⟨false, 45876758690393278⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S12G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c
      ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 45876758690393278⟩, ⟨false, 45876758690393278⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S12G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1405139888266451⟩, ⟨false, 94376189743175823⟩), (⟨false, 1502131868520692⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S12G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c
      ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 45876758690393278⟩, ⟨false, 45876758690393278⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S12G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4869757589232813⟩, ⟨false, 34165297818867432⟩), (⟨false, 4733920455235848⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S12G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c
      ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 45876758690393278⟩, ⟨false, 45876758690393278⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S12G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2554213147557630⟩, ⟨false, 4585195693079915⟩), (⟨false, 2073755727199445⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S12G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c
      ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S12G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 132716792570080⟩, ⟨false, 72830296522853⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S12G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c
      ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S12G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 316924691662182⟩, ⟨false, 204744330047509⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S12G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c
      ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S12G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1478632636167643⟩, ⟨false, 1169354532340625⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S12G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c
      ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S12G0B0.highPanels =
      [some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3200352791697776⟩, ⟨false, 2840654339042577⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S12G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c
      ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S12G0B0.highPanels =
      [some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4249111827918732⟩, ⟨false, 4050735023118804⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S12G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c
      ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S12G0B0.highPanels =
      [some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2698020542593593⟩, ⟨false, 2669759283556259⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S12G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c
      ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S12G0B0.highPanels =
      [some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138520549683641⟩, ⟨false, 138506481730345⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S12G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ⟨992950036579, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨800, 817⟩ ⟨1, 1⟩ ownCap1011B0S12G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1405139888266451⟩, ⟨false, 94376189743175823⟩), (⟨false, 1502131868520692⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4869757589232813⟩, ⟨false, 34165297818867432⟩), (⟨false, 4733920455235848⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2554213147557630⟩, ⟨false, 4585195693079915⟩), (⟨false, 2073755727199445⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 132716792570080⟩, ⟨false, 72830296522853⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 316924691662182⟩, ⟨false, 204744330047509⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1478632636167643⟩, ⟨false, 1169354532340625⟩]⟩,
      some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3200352791697776⟩, ⟨false, 2840654339042577⟩]⟩,
      some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4249111827918732⟩, ⟨false, 4050735023118804⟩]⟩,
      some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2698020542593593⟩, ⟨false, 2669759283556259⟩]⟩,
      some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138520549683641⟩, ⟨false, 138506481730345⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S12G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ⟨992950036579, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2322214536752979819⟩ ⟨800, 817⟩ ⟨1, 1⟩ ownCap1011B0S12G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S12G0B0_bds ownCap1011B0Sl00_a0_eq ownCap1011B0Sl00_endN_eq ownCap1011B0Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 45876758690393278⟩, ⟨false, 45876758690393278⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S12G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S12G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 45876758690393278⟩, ⟨false, 45876758690393278⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S12G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S12G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 45876758690393278⟩, ⟨false, 45876758690393278⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S12G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S12G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 45876758690393278⟩, ⟨false, 45876758690393278⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S12G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S12G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S12G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S12G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S12G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S12G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S12G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S12G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S12G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S12G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S12G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S12G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S12G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S12G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S12G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ownCap1011B0S12G0B0.c ⟨⟨false, 2322214536752979819⟩, ⟨false, 2322214536752979819⟩⟩ ⟨⟨false, 1248207378780001257⟩, ⟨false, 1248207378780001257⟩⟩ ⟨⟨false, 1825516290160866⟩, ⟨false, 1825516290160866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S12G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S12G0B0_fin

private theorem ownCap1011B0S12G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨51, 50⟩ ⟨817, 800⟩ ⟨23, 10⟩ ⟨992950036579, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2322214536752979819⟩ ownCap1011B0S12G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S12G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S12G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S12G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip12_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip12 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip12_head ownCap1011B0Strip12_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S12G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S12G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip13_dbase :
    computeStripDBaseHi ownCap1011B0Strip13.rhoLo ownCap1011B0Strip13.rhoHi ownCap1011B0Strip13.R
      ownCap1011B0Strip13.bRhoHiHi ownCap1011B0Strip13.bRhoLoHi ownCap1011B0Strip13.sRhoLo = some ⟨false, 2323179957986503489⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip13_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip13 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S13G0_head :
    checkSupportHGroupHeader ⟨409, 400⟩ ownCap1011B0S13G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S13G0B0_bds :
    computeSubcellBounds ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ⟨496268703009, 500000000000⟩ ⟨false, 2323179957986503489⟩
      ⟨400, 409⟩ ⟨1, 1⟩ ownCap1011B0S13G0B0 =
      some (⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩, ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩, ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩, ⟨⟨false, 47214973510515066⟩, ⟨false, 47214973510515066⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S13G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c
      ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 47214973510515066⟩, ⟨false, 47214973510515066⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S13G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1438298162562788⟩, ⟨false, 94376189743175823⟩), (⟨false, 1537628499660612⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S13G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c
      ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 47214973510515066⟩, ⟨false, 47214973510515066⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S13G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4943911532846408⟩, ⟨false, 34165297818867432⟩), (⟨false, 4806489357537643⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S13G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c
      ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 47214973510515066⟩, ⟨false, 47214973510515066⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S13G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2580757166141746⟩, ⟨false, 4585195693079915⟩), (⟨false, 2095415190427068⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S13G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c
      ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S13G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 133470457979743⟩, ⟨false, 73269480943036⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S13G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c
      ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S13G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 323308070625798⟩, ⟨false, 209027529120866⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S13G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c
      ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S13G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1494047208149072⟩, ⟨false, 1182694742771790⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S13G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c
      ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S13G0B0.highPanels =
      [some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3222096145203392⟩, ⟨false, 2861815188122113⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S13G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c
      ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S13G0B0.highPanels =
      [some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4266383948307988⟩, ⟨false, 4068796681465674⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S13G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c
      ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S13G0B0.highPanels =
      [some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2702809176475893⟩, ⟨false, 2674960091484222⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S13G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c
      ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S13G0B0.highPanels =
      [some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138541418624625⟩, ⟨false, 138529434568220⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S13G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ⟨496268703009, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨400, 409⟩ ⟨1, 1⟩ ownCap1011B0S13G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1438298162562788⟩, ⟨false, 94376189743175823⟩), (⟨false, 1537628499660612⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 4943911532846408⟩, ⟨false, 34165297818867432⟩), (⟨false, 4806489357537643⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2580757166141746⟩, ⟨false, 4585195693079915⟩), (⟨false, 2095415190427068⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 133470457979743⟩, ⟨false, 73269480943036⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 323308070625798⟩, ⟨false, 209027529120866⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1494047208149072⟩, ⟨false, 1182694742771790⟩]⟩,
      some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3222096145203392⟩, ⟨false, 2861815188122113⟩]⟩,
      some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4266383948307988⟩, ⟨false, 4068796681465674⟩]⟩,
      some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2702809176475893⟩, ⟨false, 2674960091484222⟩]⟩,
      some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138541418624625⟩, ⟨false, 138529434568220⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S13G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ⟨496268703009, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2323179957986503489⟩ ⟨400, 409⟩ ⟨1, 1⟩ ownCap1011B0S13G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S13G0B0_bds ownCap1011B0Sl00_a0_eq ownCap1011B0Sl00_endN_eq ownCap1011B0Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 47214973510515066⟩, ⟨false, 47214973510515066⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S13G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S13G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 47214973510515066⟩, ⟨false, 47214973510515066⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S13G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S13G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 47214973510515066⟩, ⟨false, 47214973510515066⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S13G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S13G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 47214973510515066⟩, ⟨false, 47214973510515066⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S13G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S13G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S13G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S13G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S13G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S13G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S13G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S13G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S13G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S13G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S13G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S13G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S13G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S13G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S13G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ownCap1011B0S13G0B0.c ⟨⟨false, 2323179957986503489⟩, ⟨false, 2323179957986503489⟩⟩ ⟨⟨false, 1253812430201951505⟩, ⟨false, 1253812430201951505⟩⟩ ⟨⟨false, 1933569384117636⟩, ⟨false, 1933569384117636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S13G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S13G0B0_fin

private theorem ownCap1011B0S13G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨817, 800⟩ ⟨409, 400⟩ ⟨23, 10⟩ ⟨496268703009, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2323179957986503489⟩ ownCap1011B0S13G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S13G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S13G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S13G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip13_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip13 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip13_head ownCap1011B0Strip13_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S13G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S13G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip14_dbase :
    computeStripDBaseHi ownCap1011B0Strip14.rhoLo ownCap1011B0Strip14.rhoHi ownCap1011B0Strip14.R
      ownCap1011B0Strip14.bRhoHiHi ownCap1011B0Strip14.bRhoLoHi ownCap1011B0Strip14.sRhoLo = some ⟨false, 2324145644088754865⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip14_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip14 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S14G0_head :
    checkSupportHGroupHeader ⟨819, 800⟩ ownCap1011B0S14G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S14G0B0_bds :
    computeSubcellBounds ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ⟨496062502597, 500000000000⟩ ⟨false, 2324145644088754865⟩
      ⟨800, 819⟩ ⟨1, 1⟩ ownCap1011B0S14G0B0 =
      some (⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩, ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩, ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩, ⟨⟨false, 48517176739434816⟩, ⟨false, 48517176739434816⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S14G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c
      ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 48517176739434816⟩, ⟨false, 48517176739434816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S14G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1470725384925942⟩, ⟨false, 94376189743175823⟩), (⟨false, 1572341727413955⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S14G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c
      ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 48517176739434816⟩, ⟨false, 48517176739434816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S14G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5016844523874759⟩, ⟨false, 34165297818867432⟩), (⟨false, 4877861867230500⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S14G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c
      ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 48517176739434816⟩, ⟨false, 48517176739434816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S14G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2607068075309811⟩, ⟨false, 4585195693079915⟩), (⟨false, 2116882078087032⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S14G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c
      ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S14G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 134228741848123⟩, ⟨false, 73711447109007⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S14G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c
      ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S14G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 329875813875891⟩, ⟨false, 213432201241288⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S14G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c
      ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S14G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1509566140427651⟩, ⟨false, 1196138526069073⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S14G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c
      ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S14G0B0.highPanels =
      [some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3243902461381167⟩, ⟨false, 2883051235675662⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S14G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c
      ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S14G0B0.highPanels =
      [some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4283638211582358⟩, ⟨false, 4086846788342294⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S14G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c
      ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S14G0B0.highPanels =
      [some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2707558319500494⟩, ⟨false, 2680118913210954⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S14G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c
      ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S14G0B0.highPanels =
      [some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138560606743333⟩, ⟨false, 138550539166625⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S14G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ⟨496062502597, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨800, 819⟩ ⟨1, 1⟩ ownCap1011B0S14G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1470725384925942⟩, ⟨false, 94376189743175823⟩), (⟨false, 1572341727413955⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5016844523874759⟩, ⟨false, 34165297818867432⟩), (⟨false, 4877861867230500⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2607068075309811⟩, ⟨false, 4585195693079915⟩), (⟨false, 2116882078087032⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 134228741848123⟩, ⟨false, 73711447109007⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 329875813875891⟩, ⟨false, 213432201241288⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1509566140427651⟩, ⟨false, 1196138526069073⟩]⟩,
      some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3243902461381167⟩, ⟨false, 2883051235675662⟩]⟩,
      some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4283638211582358⟩, ⟨false, 4086846788342294⟩]⟩,
      some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2707558319500494⟩, ⟨false, 2680118913210954⟩]⟩,
      some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138560606743333⟩, ⟨false, 138550539166625⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S14G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ⟨496062502597, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2324145644088754865⟩ ⟨800, 819⟩ ⟨1, 1⟩ ownCap1011B0S14G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S14G0B0_bds ownCap1011B0Sl00_a0_eq ownCap1011B0Sl00_endN_eq ownCap1011B0Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 48517176739434816⟩, ⟨false, 48517176739434816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S14G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S14G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 48517176739434816⟩, ⟨false, 48517176739434816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S14G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S14G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 48517176739434816⟩, ⟨false, 48517176739434816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S14G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S14G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 48517176739434816⟩, ⟨false, 48517176739434816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S14G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S14G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S14G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S14G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S14G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S14G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S14G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S14G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S14G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S14G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S14G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S14G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S14G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S14G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S14G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ownCap1011B0S14G0B0.c ⟨⟨false, 2324145644088754865⟩, ⟨false, 2324145644088754865⟩⟩ ⟨⟨false, 1259417481623901758⟩, ⟨false, 1259417481623901758⟩⟩ ⟨⟨false, 2041697053407165⟩, ⟨false, 2041697053407165⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S14G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S14G0B0_fin

private theorem ownCap1011B0S14G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨409, 400⟩ ⟨819, 800⟩ ⟨23, 10⟩ ⟨496062502597, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2324145644088754865⟩ ownCap1011B0S14G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S14G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S14G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S14G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip14_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip14 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip14_head ownCap1011B0Strip14_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S14G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S14G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen
